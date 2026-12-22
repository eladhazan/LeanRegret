module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Constructive observer pole placement

Hazan and Singh, *Introduction to Online Control*, Theorem 12.2,
in polynomial form with any number of outputs over any field. For a monic
target polynomial q of the state dimension d we construct an injection
gain making the characteristic polynomial exactly q.

For a scalar output, choose v whose first d outputs are the final coordinate vector.
The observer gain q(A)v leaves v, Av, …, A^(d−1)v unchanged as an orbit,
but subtracts q(A)v at step d. Independence of that orbit and
Cayley–Hamilton then identify the characteristic polynomial.

For multiple outputs we give a direct observer version of Heymann's lemma.
Start with a scalar projection. At each stage, a rank-one injection can extend
the independent scalar observations by one step while fixing earlier outputs.
The resulting scalar problem is solved by the same formula.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.PolePlacement

open Finset Polynomial

variable {K S : Type*} [Field K] [AddCommGroup S] [Module K S]
  {A : Module.End K S} {C : S →ₗ[K] K} {v : S} {d : ℕ}

/-- Observability map for the first d scalar outputs. -/
noncomputable def observations (A : Module.End K S) (C : S →ₗ[K] K)
    (d : ℕ) : S →ₗ[K] (Fin d → K) :=
  LinearMap.pi fun i => C.comp (A ^ i.val)

/-- A vector with output sequence 0,…,0,1 generates a linearly independent
orbit through time d−1. Apply successive shifted observations to recover the
coefficients, starting with the last one. -/
theorem independent_orbit
    (h : ∀ k < d, C ((A ^ k) v) = if k+1 = d then 1 else 0)
    (a : ℕ → K) {n : ℕ} (hn : n ≤ d)
    (hs : ∑ i ∈ range n, a i • (A ^ i) v = 0) :
    ∀ i < n, a i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have last : a n = 0 := by
      have hc := congrArg (fun z => C ((A ^ (d-(n+1))) z)) hs
      simp only [map_sum, map_smul, ← Module.End.mul_apply, ← pow_add, map_zero,
        smul_eq_mul] at hc
      rw [sum_range_succ, h _ (by omega), ite_eq_left (by omega), mul_one] at hc
      have vanish : ∑ i ∈ range n, a i * C ((A ^ (d-(n+1)+i)) v) = 0 := by
        apply sum_eq_zero
        intro i hi
        have := mem_range.mp hi
        rw [h _ (by omega), ite_eq_right (by omega), mul_zero]
      rwa [vanish, zero_add] at hc
    rw [sum_range_succ, last, zero_smul, add_zero] at hs
    intro i hi
    by_cases e : i = n
    · exact e.symm ▸ last
    · exact ih (by omega) hs i (by omega)

/-- Subtracting L times the output changes only the last step of this orbit. -/
theorem injected_orbit
    (h : ∀ k < d, C ((A ^ k) v) = if k+1 = d then 1 else 0)
    (hd : 0 < d) (L : K →ₗ[K] S) :
    let F := A - L.comp C
    (∀ k < d, (F ^ k) v = (A ^ k) v) ∧ (F ^ d) v = (A ^ d) v - L 1 := by
  let F := A - L.comp C
  have lower : ∀ k < d, (F ^ k) v = (A ^ k) v := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' F, pow_succ' A, Module.End.mul_apply, Module.End.mul_apply,
        ih (by omega)]
      change A ((A ^ k) v) - L (C ((A ^ k) v)) = _
      rw [h _ (by omega), ite_eq_right (by omega), map_zero, sub_zero]
  refine ⟨lower, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  change (F ^ (k+1)) v = _
  rw [pow_succ' F, pow_succ' A, Module.End.mul_apply, Module.End.mul_apply,
    lower _ (by omega)]
  change A ((A ^ k) v) - L (C ((A ^ k) v)) = _
  rw [h _ (by omega), ite_eq_left rfl]

theorem monic_apply {p : K[X]} (hm : p.Monic) (hd : p.natDegree = d)
    (A : Module.End K S) (v : S) :
    (aeval A p) v = (∑ i ∈ range d, p.coeff i • (A ^ i) v) + (A ^ d) v := by
  have top : p.coeff d = 1 := hd ▸ hm.coeff_natDegree
  rw [aeval_eq_sum_range, hd, sum_range_succ, top, one_smul]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]

section Finite

variable [FiniteDimensional K S]

/-- Explicit gain formula. The condition on v is one linear solve with the
observability map. -/
theorem gain_charpoly
    (h : ∀ k < d, C ((A ^ k) v) = if k+1 = d then 1 else 0)
    (hd : 0 < d) (hfin : Module.finrank K S = d) {q : K[X]}
    (hm : q.Monic) (hq : q.natDegree = d)
    {L : K →ₗ[K] S} (hL : L 1 = (aeval A q) v) :
    (A - L.comp C).charpoly = q := by
  let F := A - L.comp C
  have hf : F.charpoly.natDegree = d := F.charpoly_natDegree.trans hfin
  obtain ⟨lower, last⟩ := injected_orbit h hd L
  have eq : (aeval F F.charpoly) v = 0 := by rw [F.aeval_self_charpoly, LinearMap.zero_apply]
  rw [monic_apply F.charpoly_monic hf, last, hL, monic_apply hm hq] at eq
  have adjust (i : ℕ) (hi : i ∈ range d) :
      F.charpoly.coeff i • (F ^ i) v = F.charpoly.coeff i • (A ^ i) v :=
    congrArg _ (lower i (mem_range.mp hi))
  rw [sum_congr rfl adjust, ← sub_sub, sub_right_comm, sub_self, zero_sub, ← sub_eq_add_neg,
    ← sum_sub_distrib] at eq
  simp only [← sub_smul] at eq
  change F.charpoly = q
  ext i
  rcases lt_trichotomy i d with hi | rfl | hi
  · exact sub_eq_zero.mp (independent_orbit h
      (fun j => F.charpoly.coeff j - q.coeff j) le_rfl eq i hi)
  · rw [← hf, F.charpoly_monic.coeff_natDegree, hf, ← hq, hm.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi)]

/-- Theorem 12.2, single-output pole placement. Any monic polynomial
of the state dimension can be assigned by a rank-at-most-one correction. -/
theorem place_poles (A : Module.End K S) (C : S →ₗ[K] K)
    (observable : Function.Injective (observations A C (Module.finrank K S)))
    {q : K[X]} (hm : q.Monic) (hq : q.natDegree = Module.finrank K S) :
    ∃ L : K →ₗ[K] S, (A - L.comp C).charpoly = q := by
  let d := Module.finrank K S
  by_cases hd : d = 0
  · let F := A - (0 : K →ₗ[K] S).comp C
    exact ⟨0, (F.charpoly_monic.natDegree_eq_zero.mp (F.charpoly_natDegree.trans hd)).trans
      (hm.natDegree_eq_zero.mp (hq.trans hd)).symm⟩
  have dim : Module.finrank K S = Module.finrank K (Fin d → K) := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp observable
  obtain ⟨v, hv⟩ := onto (fun i => if i.val + 1 = d then 1 else 0)
  have h (k : ℕ) (hk : k < d) : C ((A ^ k) v) = if k+1 = d then 1 else 0 :=
    congrFun hv ⟨k, hk⟩
  exact ⟨LinearMap.toSpanSingleton K S ((aeval A q) v),
    gain_charpoly h (Nat.pos_of_ne_zero hd) rfl hm hq
      (LinearMap.toSpanSingleton_apply_one _ _ _)⟩

end Finite

variable {Y : Type*} [AddCommGroup Y] [Module K Y] {D : S →ₗ[K] Y}

/-- With fewer scalar observations than states, some state initially invisible
to the scalar observer is seen by the original sensor or by the next scalar
observation. Otherwise the invisible states form an A-invariant subspace in
the kernel of D, contradicting observability. -/
theorem next_observation
    (obs : ∀ x, (∀ k < Module.finrank K S, D ((A ^ k) x) = 0) → x = 0)
    (L : Y →ₗ[K] S) (C : S →ₗ[K] K) {m : ℕ} (hm : m < Module.finrank K S) :
    let F := A - L.comp D
    ∃ x, (∀ i < m, C ((F ^ i) x) = 0) ∧ (C ((F ^ m) x) ≠ 0 ∨ D x ≠ 0) := by
  let F := A - L.comp D
  let hidden := fun x => ∀ i < m, C ((F ^ i) x) = 0
  by_contra bad
  have step (x : S) (hx : hidden x) : C ((F ^ m) x) = 0 ∧ D x = 0 := by
    constructor
    · by_contra h
      exact bad ⟨x, hx, Or.inl h⟩
    · by_contra h
      exact bad ⟨x, hx, Or.inr h⟩
  have invariant (x : S) (hx : hidden x) : hidden (A x) := by
    have same : A x = F x := by simp [F, (step x hx).2]
    intro i hi
    rw [same, ← Module.End.mul_apply, ← pow_succ]
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with e | lt
    · change i+1 = m at e
      rw [e]
      exact (step x hx).1
    · exact hx _ lt
  have injective : Function.Injective (observations F C m) := by
    intro x y e
    have hxy : hidden (x-y) := by
      intro i hi
      have hi' : C ((F ^ i) x) = C ((F ^ i) y) := congrFun e ⟨i,hi⟩
      rw [map_sub, map_sub, hi', sub_self]
    apply sub_eq_zero.mp
    apply obs
    intro k hk
    clear hk
    apply (step _ ?_).2
    induction k with
    | zero => simpa using hxy
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact invariant _ ih
  have le := LinearMap.finrank_le_finrank_of_injective injective
  rw [Module.finrank_pi, Fintype.card_fin] at le
  exact hm.not_ge le

/-- A rank-one injection along v preserves the first n+1 scalar outputs
and adds one chosen observation to output n+1 (indices start at zero). -/
theorem extend_output {F G : Module.End K S} {n : ℕ}
    (h : ∀ i < n, C ((F ^ i) v) = 0) (hl : C ((F ^ n) v) = 1)
    (f : S →ₗ[K] K) (hg : ∀ x, G x = F x + f x • v) :
    (∀ i < n+1, ∀ x, C ((G ^ i) x) = C ((F ^ i) x)) ∧
    (∀ x, C ((G ^ (n+1)) x) = C ((F ^ (n+1)) x) + f x) := by
  have next (i : ℕ) (hi : ∀ x, C ((G ^ i) x) = C ((F ^ i) x)) (x : S) :
      C ((G ^ (i+1)) x) = C ((F ^ (i+1)) x) + f x * C ((F ^ i) v) := by
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hi, hg,
      map_add, map_smul, map_add, map_smul, smul_eq_mul]
  have same : ∀ i < n+1, ∀ x, C ((G ^ i) x) = C ((F ^ i) x) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      intro x
      rw [next i (ih (by omega)), h i (by omega), mul_zero, add_zero]
  refine ⟨same, fun x => ?_⟩
  rw [next n (same n (by omega)), hl, mul_one]

/-- Observer version of Heymann's lemma. A preliminary gain and a scalar
projection can make one output distinguish all the states. The witness v
has first nonzero scalar output at time n. -/
theorem scalar_reduction
    (obs : ∀ x, (∀ k < Module.finrank K S, D ((A ^ k) x) = 0) → x = 0)
    (n : ℕ) (hn : n < Module.finrank K S) :
    ∃ (L : Y →ₗ[K] S) (p : Y →ₗ[K] K) (v : S),
      let F := A - L.comp D
      let C := p.comp D
      (∀ i < n, C ((F ^ i) v) = 0) ∧ C ((F ^ n) v) = 1 := by
  induction n with
  | zero =>
    obtain ⟨x, _, h⟩ := next_observation obs 0 0 hn
    have hdx : D x ≠ 0 := h.resolve_left (by simp)
    obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one K hdx
    exact ⟨0, p, x, by simp [hp]⟩
  | succ n ih =>
    obtain ⟨L, p, v, h, hl⟩ := ih (by omega)
    let F := A - L.comp D
    let C := p.comp D
    obtain ⟨x, hx, seen⟩ := next_observation obs L C hn
    by_cases e : C ((F ^ (n+1)) x) = 0
    · obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K (seen.resolve_left (not_not.mpr e))
      let M := L - (LinearMap.toSpanSingleton K S v).comp g
      let G := A - M.comp D
      have update (z : S) : G z = F z + (g.comp D) z • v := by
        change A z - (L (D z) - g (D z) • v) = (A z - L (D z)) + g (D z) • v
        rw [sub_sub_eq_add_sub, add_sub_right_comm]
      obtain ⟨same, last⟩ := extend_output h hl (g.comp D) update
      refine ⟨M, p, x, ?_, ?_⟩
      · intro i hi
        exact (same i hi x).trans (hx i hi)
      · change C ((G ^ (n+1)) x) = 1
        rw [last, e, zero_add, LinearMap.comp_apply, hg]
    · refine ⟨L, p, (C ((F ^ (n+1)) x))⁻¹ • x, ?_, ?_⟩
      · intro i hi
        change C ((F ^ i) (_ • x)) = 0
        rw [map_smul, map_smul, hx i hi, smul_zero]
      · change C ((F ^ (n+1)) (_ • x)) = 1
        rw [map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ e]

variable [FiniteDimensional K S]

/-- Theorem 12.2 in characteristic-polynomial form, for arbitrary output
dimension. Observability means the only state with d zero outputs is zero.
The final gain combines the preliminary injection and the scalar gain. -/
theorem place_poles_multi (A : Module.End K S) (D : S →ₗ[K] Y)
    (obs : ∀ x, (∀ k < Module.finrank K S, D ((A ^ k) x) = 0) → x = 0)
    {q : K[X]} (hm : q.Monic) (hq : q.natDegree = Module.finrank K S) :
    ∃ L : Y →ₗ[K] S, (A - L.comp D).charpoly = q := by
  by_cases hd : Module.finrank K S = 0
  · let F := A - (0 : Y →ₗ[K] S).comp D
    exact ⟨0, (F.charpoly_monic.natDegree_eq_zero.mp (F.charpoly_natDegree.trans hd)).trans
      (hm.natDegree_eq_zero.mp (hq.trans hd)).symm⟩
  let n := Module.finrank K S - 1
  have dim : n + 1 = Module.finrank K S := Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)
  obtain ⟨L, p, v, lower, last⟩ := scalar_reduction obs n (by omega)
  let F := A - L.comp D
  let C := p.comp D
  have hv (k : ℕ) (hk : k < Module.finrank K S) :
      C ((F ^ k) v) = if k+1 = Module.finrank K S then 1 else 0 := by
    by_cases h : k = n
    · rw [h, ite_eq_left dim]
      exact last
    · rw [ite_eq_right (by omega)]
      exact lower k (by omega)
  let M := LinearMap.toSpanSingleton K S ((aeval F q) v)
  refine ⟨L + M.comp p, ?_⟩
  have identity : A - (L + M.comp p).comp D = F - M.comp C := by
    ext x
    simp only [F, C, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      sub_sub]
  rw [identity]
  exact gain_charpoly hv (Nat.pos_of_ne_zero hd) rfl hm hq
    (LinearMap.toSpanSingleton_apply_one _ _ _)

end LeanOptimization.OnlineControl.PolePlacement
