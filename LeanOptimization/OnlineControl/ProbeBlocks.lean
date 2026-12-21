module

public import LeanOptimization.OnlineControl.Concentration

/-!
# Probe blocks for the matrix Azuma argument

For a fixed lag in Lemma 8.2, the past is the prefix of all blocks already
completed. Flipping just the sign attached to one column of the new moment
leaves the past unchanged and negates that column's centered increment.
The same pairing bounds its norm by the state bound.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Concentration
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]
variable {n k T : ℕ} {γ : ℝ}

/-- Earlier blocks, padded by a fixed value starting at the current block. -/
def past (k t : ℕ) (ω : Cube T U) : Cube T U :=
  fun i u => if i.val < t*(k+1) then ω i u else false

omit [Fintype U] in
private theorem flip_twice (s : ℕ) (u : U) : Function.Involutive (flip (T := T) s u) := by
  intro ω
  funext i v
  unfold flip
  split <;> simp_all

omit [Fintype U] in
private theorem flip_past (k t : ℕ) (u : U) (ω : Cube T U) :
    past k t (flip (t*(k+1)) u ω) = past k t ω := by
  funext i v
  by_cases h : i.val < t*(k+1)
  · simp [past, flip, h, h.ne]
  · simp [past, h]

omit [Fintype U] [DecidableEq U] in
private theorem sign_sq (ω : Cube T U) (s : ℕ) (hs : s < T) (u : U) :
    probe ω s u ^ 2 = 1 := by
  simp only [probe, dite_eq_left hs]
  split <;> norm_num

omit [Fintype U] in
private theorem flipped_sign (ω : Cube T U) (s : ℕ) (hs : s < T) (u : U) :
    probe (flip s u ω) s u = -probe ω s u := by
  cases he : ω ⟨s,hs⟩ u <;> simp [probe, flip, hs, he]

variable (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)

/-- The centered matrix at block `t`, lag `j`. -/
def blockError (k j t : ℕ) (ω : Cube T U) : Matrix X U ℝ :=
  Matrix.of fun x u => err A B w k j x u t ω

omit [DecidableEq U] in
theorem block_sum (hn : 0 < n) (j : Fin (k+1)) (ω : Cube (n*(k+1)) U) :
    ∑ t ∈ range n, blockError A B w k j.val t ω =
      (n : ℝ) • (estimate A B w n k j.val ω - A^j.val * B) := by
  ext x u
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  exact centered A B w hn j.val x u ω

omit [DecidableEq U] in
/-- The accumulated centered matrix is determined by the preceding blocks. -/
theorem block_known (j : Fin (k+1)) (t : ℕ) (ht : t < n)
    (ω ω' : Cube (n*(k+1)) U) (h : past k t ω = past k t ω') :
    ∑ i ∈ range t, blockError A B w k j.val i ω =
      ∑ i ∈ range t, blockError A B w k j.val i ω' := by
  have pr (p : ℕ) (hp : p < t*(k+1)) : probe ω p = probe ω' p := by
    funext u
    have hp' := hp.trans (Nat.mul_lt_mul_of_pos_right ht (by omega))
    have same : ω ⟨p,hp'⟩ u = ω' ⟨p,hp'⟩ u := by
      simpa [past, hp] using congrFun (congrFun h ⟨p,hp'⟩) u
    simp [probe, hp', same]
  have st (p : ℕ) (hp : p ≤ t*(k+1)) : state A B w ω p = state A B w ω' p := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [state, state, ih (by omega), pr p hp]
  refine sum_congr rfl fun i hi => ?_
  have htime : (i+1)*(k+1) ≤ t*(k+1) := Nat.mul_le_mul_right _ (mem_range.mp hi)
  rw [Nat.add_mul, one_mul] at htime
  ext x u
  simp only [blockError, Matrix.of_apply, err, st (i*(k+1)+j.val+1) (by omega),
    pr (i*(k+1)) (by omega)]

private theorem pair_identity (j t : ℕ) (ht : t*(k+1) < T) (ω : Cube T U) (x : X) (u : U) :
    err A B w k j x u t ω =
      (state A B w ω (t*(k+1)+j+1) x +
      state A B w (flip (t*(k+1)) u ω) (t*(k+1)+j+1) x) / 2 * probe ω (t*(k+1)) u := by
  have h := congrFun (impulse A B w (t*(k+1)) j u ω) x
  change state A B w ω (t*(k+1)+j+1) x -
      state A B w (flip (t*(k+1)) u ω) (t*(k+1)+j+1) x =
      2 * probe ω (t*(k+1)) u * (A^j * B) x u at h
  unfold err
  linear_combination probe ω (t*(k+1)) u / 2 * h + (A^j * B) x u * sign_sq ω _ ht u

/-- Conditional centering on every atom, including atoms with no samples. -/
theorem block_center (j : Fin (k+1)) (t : ℕ) (ht : t < n) (a : Cube (n*(k+1)) U) :
    ∑ ω with past k t ω = a, blockError A B w k j.val t ω = 0 := by
  ext x u
  rw [Matrix.sum_apply, Matrix.zero_apply]
  have hs := Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < k+1)
  let e := (flip_twice (T := n*(k+1)) (t*(k+1)) u).toPerm _
  let f := err A B w k j.val x u t (T := n*(k+1))
  let s := univ.filter fun ω => past k t ω = a
  have h : ∑ ω ∈ s, f ω = ∑ ω ∈ s, -f ω := by
    apply sum_equiv e
    · intro ω
      simp only [s, e, Function.Involutive.coe_toPerm, mem_filter, mem_univ, flip_past]
    · intro ω _
      change err A B w k j.val x u t ω =
        -err A B w k j.val x u t (flip (t*(k+1)) u ω)
      rw [pair_identity A B w _ _ hs, pair_identity A B w _ _ hs,
        flip_twice _ _ ω, flipped_sign ω _ hs, add_comm, mul_neg, neg_neg]
  rw [sum_neg_distrib] at h
  change ∑ ω ∈ s, f ω = 0
  linarith only [h]

/-- The state bound controls every column, hence also the Frobenius norm.
A factor of two already suffices for this centered moment. -/
theorem block_bound [Nonempty U] (j : Fin (k+1)) (hγ : 0 ≤ γ)
    (gain : HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) (n*(k+1)) γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1)
    (t : ℕ) (ht : t < n) (ω : Cube (n*(k+1)) U) :
    ‖blockError A B w k j.val t ω‖ ≤ 4 * Fintype.card U * γ := by
  have htime : (t+1)*(k+1) ≤ n*(k+1) := Nat.mul_le_mul_right _ ht
  rw [Nat.add_mul, one_mul] at htime
  have hs : t*(k+1) < n*(k+1) := by omega
  let p := t*(k+1)+j.val+1
  have hp : p ≤ n*(k+1) := by unfold p; omega
  have bd := state_energy A B w gain hb hw
  have col (u : U) : ∑ x, (blockError A B w k j.val t ω x u)^2 ≤
      4 * Fintype.card U * γ^2 := by
    let z := flip (t*(k+1)) u ω
    have point (x : X) : 2 * (blockError A B w k j.val t ω x u)^2 ≤
        (state A B w ω p x)^2 + (state A B w z p x)^2 := by
      rw [blockError, Matrix.of_apply, pair_identity A B w _ _ hs, mul_pow,
        sign_sq ω _ hs, mul_one]
      unfold p z
      linarith only [sq_nonneg (state A B w ω p x - state A B w z p x)]
    have add := sum_le_sum (s := univ) fun x _ => point x
    rw [← mul_sum, sum_add_distrib] at add
    have lhs := bd ω p hp
    have rhs := bd z p hp
    unfold energy at lhs rhs
    linarith only [add, lhs, rhs]
  refine le_trans (b := 2 * Fintype.card U * γ) ?_ ?_
  · apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sq]
    refine (sum_le_sum (s := univ) fun u _ => col u).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  · gcongr
    norm_num

end
end LeanOptimization.OnlineControl.Concentration
