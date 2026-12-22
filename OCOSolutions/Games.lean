module

public import Mathlib.Analysis.Matrix.Order
public import LeanOCO.Chapter09.MeasureBatch
public import LeanOCO.Chapter09.MeasureERM
public import LeanOCO.Chapter08.Play
public import LeanOCO.Chapter08.Sion
public import LeanOCO.Chapter08.LPGame
public import LeanOCO.Chapter08.SDP
public import LeanOCO.Chapter09.Exercises
public import LeanOCO.Chapter09.RandomIterate
public import LeanOCO.Chapter09.Hinge
public import LeanOCO.Chapter09.Rectangle
public import LeanOCO.Chapter09.Hyperplane

@[expose] public section

/-!
# Games, optimization and learning

The public library supplies the background results, including the library's
alternative proofs via Sion and Helly. We also use the same constant-rate
regret lemma for the residual game and for centered hinge loss.
-/

noncomputable section
namespace OCOSolutions.Games

open Finset Real LeanOCO.Chapter02 LeanOCO.Chapter03 LeanOCO.Chapter05
open LeanOCO.Chapter08 LeanOCO.Chapter09
open scoped Classical Topology

/-- 8.1. Matching pennies with the second row duplicated. -/
def pennies (i : Fin 3) (j : Bool) : ℝ :=
  if i = 0 then (if j then 1 else -1) else (if j then -1 else 1)

def splitMass (a : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 1/2 else if i = 1 then a else 1/2-a

theorem split_saddle (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) (1/2)) :
    Saddle pennies (splitMass a) (fun _ => 1/2) 0 := by
  obtain ⟨hl,hu⟩ := ha
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,against_columns.mp ?_,against_rows.mp ?_⟩
  · intro i
    unfold splitMass
    split_ifs <;> linarith
  · norm_num [Fin.sum_univ_succ, splitMass]
  · intro
    norm_num
  · norm_num
  · intro j
    cases j <;> norm_num [colCost, Fin.sum_univ_succ, splitMass, pennies]
  · intro i
    by_cases h : i = 0 <;> norm_num [rowCost, pennies, h]

theorem multiple_equilibria :
    ∃ p q, p ≠ q ∧ Saddle pennies p (fun _ => 1/2) 0 ∧
      Saddle pennies q (fun _ => 1/2) 0 := by
  refine ⟨_, _, ?_, split_saddle 0 (by constructor <;> norm_num),
    split_saddle (1/2) (by constructor <;> norm_num)⟩
  intro he
  have h := congrFun he 1
  norm_num [splitMass] at h

/-- 8.2. Direct application of Sion on the compact domains. This proof
does not require bounds on derivatives or even differentiability. -/
theorem continuous_minimax {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (kx : IsCompact X) (ky : IsCompact Y) (cx : Convex ℝ X) (cy : Convex ℝ Y)
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hrow : ∀ y ∈ Y, ConvexOn ℝ X (fun x => f x y))
    (hcol : ∀ x ∈ X, ConcaveOn ℝ Y (fun y => f x y)) :
    (∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y f a b) ∧
      (⨅ x : X, ⨆ y : Y, f x y) = (⨆ y : Y, ⨅ x : X, f x y) :=
  ⟨convex_concave_saddle nx ny kx ky cx cy hf hrow hcol,
   convex_concave_minimax nx ny kx ky cx cy hf hrow hcol⟩

section LinearProgram

variable {I J : Type*} [Fintype I] [Fintype J]

/-- 8.3. In the skew-symmetric game the last coordinate is essential.
Existence of an LP optimum is equivalent to existence of an equilibrium
with positive last coordinate, even for infeasible or unbounded input. -/
theorem optimum_iff_game (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) :
    (∃ x, LP.Primal A b x ∧ ∀ z, LP.Primal A b z →
      (∑ j, c j * x j) ≤ ∑ j, c j * z j) ↔
    ∃ w, Saddle (lpGame A b c) w w 0 ∧ 0 < w (.inr (.inr ())) := by
  rw [lpGame_iff_optimal]
  constructor
  · rintro ⟨x,hx,hmin⟩
    by_cases hd : ∃ y, LP.Dual A c y
    · obtain ⟨y,hy⟩ := hd
      exact LP.strong_duality hx hy
    obtain ⟨z,hz,hlt⟩ := LP.primal_unbounded hd hx (∑ j, c j * x j)
    exact False.elim (not_lt_of_ge (hmin z hz) hlt)
  · rintro ⟨x,y,hx,hy,he⟩
    exact ⟨x,hx,fun z hz => he.trans_le (LP.weak_duality hz hy)⟩

end LinearProgram

section BoundedLP

open Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

/-- 8.3. A finite formula for the mass bound, valid over the reals.
Attach equations forcing all coordinates outside S to zero. -/
def restricted (M : Matrix I J ℝ) (S : Finset J) : Matrix (I ⊕ J) J ℝ :=
  Matrix.of fun i k => match i with
    | .inl r => M r k
    | .inr j => if j ∈ S then 0 else if k = j then 1 else 0

omit [Fintype I] in
theorem restricted_eq (M : Matrix I J ℝ) (q : I → ℝ) (S : Finset J) (x : J → ℝ) :
    restricted M S *ᵥ x = Sum.elim q (fun _ => 0) ↔
      M *ᵥ x = q ∧ ∀ j ∉ S, x j = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i => congrFun h (.inl i), ?_⟩
    intro j hj
    simpa [restricted,mulVec,dotProduct,hj] using congrFun h (.inr j)
  · rintro ⟨h,hx⟩
    funext i
    rcases i with i | j
    · exact congrFun h i
    · by_cases hj : j ∈ S
      · simp [restricted,mulVec,dotProduct,hj]
      · simp [restricted,mulVec,dotProduct,hj,hx j hj]

def basicCandidate [DecidableEq J] (M : Matrix I J ℝ) (q : I → ℝ)
    (S : Finset J) : J → ℝ :=
  let N := restricted M S
  (Nᴴ * N)⁻¹ *ᵥ (Nᴴ *ᵥ (Sum.elim q (fun _ => 0)))

def massBound [DecidableEq J] (M : Matrix I J ℝ) (q : I → ℝ) : ℝ :=
  1 + ∑ S : Finset J, |∑ j, basicCandidate M q S j|

theorem massBound_pos [DecidableEq J] (M : Matrix I J ℝ) (q : I → ℝ) :
    0 < massBound M q := by
  unfold massBound
  positivity

omit [Fintype I] in
/-- A positive kernel direction allows a step to a proper face while
keeping nonnegativity and the entire right-hand side unchanged. -/
theorem drop_support {M : Matrix I J ℝ} {x d : J → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hd : M *ᵥ d = 0) (hs : ∀ j, x j = 0 → d j = 0) (hp : ∃ j, 0 < d j) :
    ∃ y : J → ℝ, (∀ j, 0 ≤ y j) ∧ M *ᵥ y = M *ᵥ x ∧
      (univ.filter (fun j => 0 < y j)) ⊂ (univ.filter (fun j => 0 < x j)) := by
  let S := univ.filter (fun j => 0 < d j)
  obtain ⟨j,hj⟩ := hp
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image (fun i => x i/d i) ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hdk := (mem_filter.mp hk).2
  have hxk : 0 < x k := (hx k).lt_of_ne (fun h => hdk.ne' (hs k h.symm))
  let a := x k/d k
  let y := x - a • d
  refine ⟨y,?_,by rw [show y = x - a • d from rfl,mulVec_sub,mulVec_smul,hd,smul_zero,sub_zero],?_,?_⟩
  · intro i
    change 0 ≤ x i - a*d i
    apply sub_nonneg.mpr
    by_cases h : 0 < d i
    · exact (le_div_iff₀ h).mp (hmin i (mem_filter.mpr ⟨mem_univ _,h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hx k) hdk.le)
        (le_of_not_gt h)).trans (hx i)
  · intro i hi
    have hh := (mem_filter.mp hi).2
    change 0 < x i - a*d i at hh
    refine mem_filter.mpr ⟨mem_univ _,(hx i).lt_of_ne ?_⟩
    intro h
    rw [hs i h.symm,← h,mul_zero,sub_zero] at hh
    exact (lt_irrefl _ hh)
  · intro h
    have hh := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ k,hxk⟩))).2
    change 0 < x k - (x k/d k) * d k at hh
    rw [div_mul_cancel₀ _ hdk.ne',sub_self] at hh
    exact lt_irrefl _ hh

/-- Enumerating candidate supports and solving normal equations yields a
valid bound without an integrality or generic-position assumption. -/
theorem massBound_spec [DecidableEq J] (M : Matrix I J ℝ) (q : I → ℝ)
    (hf : ∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ M *ᵥ x = q) :
    ∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ M *ᵥ x = q ∧ (∑ j,x j) ≤ massBound M q := by
  let support := fun x : J → ℝ => univ.filter (fun j => 0 < x j)
  let good := fun S => ∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ M *ᵥ x = q ∧ support x = S
  let family := univ.filter good
  obtain ⟨z,hz,hz'⟩ := hf
  obtain ⟨S,hS,hmin⟩ := family.exists_min_image Finset.card
    ⟨support z,mem_filter.mpr ⟨mem_univ _,z,hz,hz',rfl⟩⟩
  obtain ⟨x,hx,hq,hxs⟩ := (mem_filter.mp hS).2
  subst S
  let N := restricted M (support x)
  have hNx : N *ᵥ x = Sum.elim q (fun _ => 0) :=
    (restricted_eq _ _ _ _).mpr ⟨hq, fun j hj =>
      (hx j).eq_or_lt.elim Eq.symm (fun ht =>
        False.elim (hj (mem_filter.mpr ⟨mem_univ _,ht⟩)))⟩
  have kernel (d : J → ℝ) (hd : N *ᵥ d = 0) (j : J) : d j ≤ 0 := by
    by_contra! hp
    have hN : N *ᵥ d = Sum.elim (fun _ => 0) (fun _ => 0) := hd.trans (by
      funext i; cases i <;> rfl)
    obtain ⟨hd',hs⟩ := (restricted_eq _ _ _ _).mp hN
    obtain ⟨y,hy,he,ht⟩ := drop_support hx hd'
      (fun i hi => hs i (by simp [support,hi])) ⟨j,hp⟩
    exact not_le_of_gt (card_lt_card ht) (hmin (support y)
      (mem_filter.mpr ⟨mem_univ _,y,hy,he.trans hq,rfl⟩))
  have hinj : Function.Injective (Nᴴ * N).mulVec := by
    intro a b hab
    have he := (conjTranspose_mul_self_mulVec_eq_zero N (a-b)).mp
      (by rw [mulVec_sub, hab, sub_self])
    have he' : N *ᵥ (b-a) = 0 := by rw [← neg_sub,mulVec_neg,he,neg_zero]
    funext j
    exact le_antisymm (sub_nonpos.mp (kernel _ he j)) (sub_nonpos.mp (kernel _ he' j))
  have hdet := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hinj)
  have he : basicCandidate M q (support x) = x := by
    change (Nᴴ * N)⁻¹ *ᵥ (Nᴴ *ᵥ (Sum.elim q (fun _ => 0))) = x
    rw [← hNx,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ hdet,one_mulVec]
  refine ⟨x,hx,hq,?_⟩
  have hh := single_le_sum (f := fun S => |∑ j,basicCandidate M q S j|)
    (fun _ _ => abs_nonneg _) (mem_univ (support x))
  rw [he] at hh
  exact (le_abs_self _).trans (hh.trans (le_add_of_nonneg_left zero_le_one))


/-- The extra row absorbs the unused mass. The opponent chooses a signed
equation or the zero column, which also covers an empty system. -/
def residualEntry (M : Matrix I J ℝ) (q : I → ℝ) (B : ℝ) (i : I) : J ⊕ Unit → ℝ
  | .inl j => M i j * B - q i
  | .inr _ => -q i

def residualGame (M : Matrix I J ℝ) (q : I → ℝ) (B : ℝ) (j : J ⊕ Unit) :
    I ⊕ I ⊕ Unit → ℝ
  | .inl i => residualEntry M q B i j
  | .inr (.inl i) => -residualEntry M q B i j
  | .inr (.inr _) => 0

def unpack (B : ℝ) (p : J ⊕ Unit → ℝ) (j : J) : ℝ := B * p (.inl j)

omit [Fintype I] in
theorem residual_iff (M : Matrix I J ℝ) (q : I → ℝ) (B : ℝ) {p : J ⊕ Unit → ℝ}
    (hp : InSimplex p) :
    (∀ j, colCost (residualGame M q B) p j ≤ 0) ↔ M *ᵥ unpack B p = q := by
  have hsum : (∑ j,p (.inl j)) + p (.inr ()) = 1 := by
    simpa [Fintype.sum_sum_type] using hp.2
  have hrow (i : I) :
      ∑ j, p j * residualEntry M q B i j = (M *ᵥ unpack B p) i - q i := by
    rw [Fintype.sum_sum_type]
    simp only [residualEntry,mul_sub,sum_sub_distrib,← sum_mul,mul_neg,
      Fintype.sum_unique,mulVec,dotProduct,unpack]
    have h : (∑ j,p (.inl j)*(M i j*B)) = ∑ j,M i j*(B*p (.inl j)) :=
      sum_congr rfl fun _ _ => by ring
    rw [h]
    linarith only [congrArg (fun r => r*q i) hsum]
  have hpos (i : I) : colCost (residualGame M q B) p (.inl i) =
      (M *ᵥ unpack B p) i - q i := hrow i
  have hneg (i : I) : colCost (residualGame M q B) p (.inr (.inl i)) =
      -((M *ᵥ unpack B p) i - q i) := by
    simp only [colCost,residualGame,mul_neg,sum_neg_distrib,hrow]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.mp (le_antisymm ((hpos i).symm.trans_le (h _))
      (neg_nonpos.mp ((hneg i).symm.trans_le (h _))))
  · rintro he (i|i|⟨⟩)
    · rw [hpos,he,sub_self]
    · rw [hneg,he,sub_self,neg_zero]
    · simp [colCost,residualGame]

theorem residual_classifies [DecidableEq J] (M : Matrix I J ℝ) (q : I → ℝ)
    {p y v} (h : Saddle (residualGame M q (massBound M q)) p y v) :
    0 ≤ v ∧ ((∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ M *ᵥ x = q) ↔ v = 0) ∧
    (v = 0 → (∀ j, 0 ≤ unpack (massBound M q) p j) ∧ M *ᵥ unpack (massBound M q) p = q) := by
  have hcol := against_columns.mpr h.2.2.1
  have hn : 0 ≤ v := by
    simpa [colCost,residualGame] using hcol (.inr (.inr ()))
  let B := massBound M q
  have hb : 0 < B := massBound_pos M q
  have decode (hv : v = 0) : (∀ j, 0 ≤ unpack B p j) ∧ M *ᵥ unpack B p = q :=
    ⟨fun j => mul_nonneg hb.le (h.1.1 _),
      (residual_iff M q B h.1).mp (fun i => (hcol i).trans_eq hv)⟩
  refine ⟨hn,⟨?_,fun hv => ⟨_,decode hv⟩⟩,decode⟩
  intro hf
  obtain ⟨x,hx,hq,hs⟩ := massBound_spec M q hf
  let z : J ⊕ Unit → ℝ := Sum.elim (fun j => x j/B) (fun _ => 1 - (∑ j,x j)/B)
  have hz : InSimplex z := by
    constructor
    · rintro (j|⟨⟩)
      · exact div_nonneg (hx j) hb.le
      · exact sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by rw [one_mul]; exact hs))
    · simp only [Fintype.sum_sum_type,Fintype.sum_unique]
      change (∑ j,x j/B) + (1 - (∑ j,x j)/B) = 1
      rw [← sum_div]
      ring
  have hu : unpack B z = x := by
    funext j
    change B * (x j/B) = x j
    field_simp
  have hw := (residual_iff M q B hz).mpr (by rw [hu,hq])
  exact le_antisymm ((h.2.2.2 z hz).trans (against_columns.mp hw y h.2.1)) hn


/-- Variables are x, y, primal slack and dual slack, in that order. -/
def certificateMatrix (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) :
    Matrix (I ⊕ J ⊕ Unit) (J ⊕ I ⊕ I ⊕ J) ℝ :=
  Matrix.of fun i j => match i,j with
    | .inl r,.inl k => A r k
    | .inl r,.inr (.inr (.inl l)) => if l = r then -1 else 0
    | .inr (.inl k),.inr (.inl r) => A r k
    | .inr (.inl k),.inr (.inr (.inr l)) => if l = k then 1 else 0
    | .inr (.inr _),.inl k => c k
    | .inr (.inr _),.inr (.inl r) => -b r
    | _,_ => 0

def certificateTarget (b : I → ℝ) (c : J → ℝ) : I ⊕ J ⊕ Unit → ℝ
  | .inl i => b i
  | .inr (.inl j) => c j
  | .inr (.inr _) => 0

theorem certificate_iff (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ)
    (z : J ⊕ I ⊕ I ⊕ J → ℝ) :
    certificateMatrix A b c *ᵥ z = certificateTarget b c ↔
      (∀ i, (∑ j, A i j * z (.inl j)) - z (.inr (.inr (.inl i))) = b i) ∧
      (∀ j, (∑ i, z (.inr (.inl i)) * A i j) + z (.inr (.inr (.inr j))) = c j) ∧
      (∑ j, c j * z (.inl j)) = ∑ i, z (.inr (.inl i)) * b i := by
  have h1 (i : I) : (certificateMatrix A b c *ᵥ z) (.inl i) =
      (∑ j, A i j * z (.inl j)) - z (.inr (.inr (.inl i))) := by
    simp [certificateMatrix,mulVec,dotProduct,Fintype.sum_sum_type,sub_eq_add_neg]
  have h2 (j : J) : (certificateMatrix A b c *ᵥ z) (.inr (.inl j)) =
      (∑ i, z (.inr (.inl i)) * A i j) + z (.inr (.inr (.inr j))) := by
    simp [certificateMatrix,mulVec,dotProduct,Fintype.sum_sum_type,mul_comm]
  have h3 : (certificateMatrix A b c *ᵥ z) (.inr (.inr ())) =
      (∑ j, c j * z (.inl j)) - ∑ i, z (.inr (.inl i)) * b i := by
    simp [certificateMatrix,mulVec,dotProduct,Fintype.sum_sum_type,mul_comm,
      neg_mul,sum_neg_distrib,sub_eq_add_neg]
  constructor
  · intro h
    exact ⟨fun i => (h1 i).symm.trans (congrFun h (.inl i)),
      fun j => (h2 j).symm.trans (congrFun h (.inr (.inl j))),
      sub_eq_zero.mp (h3.symm.trans (congrFun h (.inr (.inr ()))))⟩
  · rintro ⟨hp,hd,hg⟩
    funext r
    rcases r with i|j|⟨⟩
    · exact (h1 i).trans (hp i)
    · exact (h2 j).trans (hd j)
    · exact h3.trans (sub_eq_zero.mpr hg)

def minimizesLP (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) (x : J → ℝ) : Prop :=
  LP.Primal A b x ∧ ∀ u, LP.Primal A b u → (∑ j,c j*x j) ≤ ∑ j,c j*u j

theorem extract_optimum (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ)
    (z : J ⊕ I ⊕ I ⊕ J → ℝ) (hz : ∀ i, 0 ≤ z i)
    (he : certificateMatrix A b c *ᵥ z = certificateTarget b c) :
    minimizesLP A b c (fun j => z (.inl j)) := by
  obtain ⟨h1,h2,h3⟩ := (certificate_iff A b c z).mp he
  have hd : LP.Dual A c (fun i => z (.inr (.inl i))) :=
    ⟨fun i => hz _,fun j => (le_add_of_nonneg_right (hz _)).trans_eq (h2 j)⟩
  exact ⟨⟨fun j => hz _,fun i => (h1 i).symm.trans_le (sub_le_self _ (hz _))⟩,
    fun u hu => h3.trans_le (LP.weak_duality hu hd)⟩

theorem build_certificate (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ)
    (hf : ∃ x, minimizesLP A b c x) :
    ∃ z : J ⊕ I ⊕ I ⊕ J → ℝ, (∀ i, 0 ≤ z i) ∧
      certificateMatrix A b c *ᵥ z = certificateTarget b c := by
  obtain ⟨u,hu,hmin⟩ := hf
  have hd : ∃ y, LP.Dual A c y := by
    by_contra h
    obtain ⟨z,hz,hlt⟩ := LP.primal_unbounded h hu (∑ j,c j*u j)
    exact not_lt_of_ge (hmin _ hz) hlt
  obtain ⟨v,hv⟩ := hd
  obtain ⟨x,y,hx,hy,hg⟩ := LP.strong_duality hu hv
  let s := fun i => (∑ j,A i j*x j) - b i
  let t := fun j => c j - ∑ i,y i*A i j
  let z := Sum.elim x (Sum.elim y (Sum.elim s t))
  refine ⟨z,?_,(certificate_iff A b c z).mpr ⟨?_,?_,hg⟩⟩
  · rintro (j|i|i|j)
    · exact hx.1 j
    · exact hy.1 i
    · exact sub_nonneg.mpr (hx.2 i)
    · exact sub_nonneg.mpr (hy.2 j)
  · intro i
    exact sub_sub_cancel _ _
  · intro j
    exact add_sub_cancel _ _

/-- Single game with a bound computed from the input. Every saddle
strategy decodes when the value is zero. A positive value rules out
a primal optimum, including both infeasible and unbounded programs. -/
theorem bounded_lp_game [DecidableEq I] [DecidableEq J]
    (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) :
    let M := certificateMatrix A b c
    let q := certificateTarget b c
    let B := massBound M q
    let L := residualGame M q B
    (∃ v p y, Saddle L p y v) ∧ ∀ v p y, Saddle L p y v →
      0 ≤ v ∧ ((∃ x, minimizesLP A b c x) ↔ v = 0) ∧
      (v = 0 → minimizesLP A b c (fun j => unpack B p (.inl j))) := by
  intro M q B L
  refine ⟨minimax L,?_⟩
  intro v p y h
  obtain ⟨hn,he,hd⟩ := residual_classifies M q h
  have decode (hv : v = 0) := extract_optimum A b c _ (hd hv).1 (hd hv).2
  exact ⟨hn,⟨fun hf => he.mp (build_certificate A b c hf),fun hv => ⟨_,decode hv⟩⟩,decode⟩

end BoundedLP

section PlayedGame

variable {I J : Type*} [Fintype I] [Fintype J]

open Filter

/-- 8.4. The mean *realized payoff* converges. The strategies need not. -/
theorem average_value [Nonempty I] [Nonempty J] {R C : ℕ → ℝ}
    {A : I → J → ℝ} {x : ℕ → I → ℝ} {y : ℕ → J → ℝ}
    (hx : ∀ t, InSimplex (x t)) (hy : ∀ t, InSimplex (y t))
    (hr : ∀ T : ℕ, 0 < T → ∀ u, InSimplex u → (∑ t ∈ range T, payoff A (x t) (y t)) ≤
      (∑ t ∈ range T, payoff A u (y t)) + R T)
    (hc : ∀ T : ℕ, 0 < T → ∀ w, InSimplex w → (∑ t ∈ range T, payoff A (x t) w) ≤
      (∑ t ∈ range T, payoff A (x t) (y t)) + C T)
    (hR : Tendsto (fun T => R T / T) atTop (𝓝 0))
    (hC : Tendsto (fun T => C T / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (∑ t ∈ range T, payoff A (x t) (y t)) / T)
      atTop (𝓝 (sInf (rowValues A))) :=
  repeated_payoff_tendsto hx hy hr hc hR hC

end PlayedGame

section Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {T : ℕ} {R G : ℝ} {x g : ℕ → E} {u : E}

/-- Constant stepsize regret starting at the origin. Only the comparator
norm enters. A bound on the diameter would be twice as large. -/
theorem fixed_step (hK : Convex ℝ K) (hT : 0 < T) (hR : 0 < R) (hG : 0 < G)
    (hu : u ∈ K) (hr : ‖u‖ ≤ R) (h0 : x 0 = 0)
    (run : IsOGDRun K T (fun _ => R / (G * √T)) x g)
    (hg : ∀ t < T, ‖g t‖ ≤ G) :
    (∑ t ∈ range T, inner ℝ (g t) (x t - u)) ≤ R * G * √T := by
  let η := R / (G * √T)
  have hp : 0 < η := by unfold η; positivity
  have h (t : ℕ) (ht : t ∈ range T) :
      2 * inner ℝ (g t) (x t - u) ≤
        η⁻¹ * (‖x t - u‖ ^ 2 - ‖x (t+1) - u‖ ^ 2) + η * G^2 :=
    run.two_inner_le hK hu (mem_range.mp ht) (hg t (mem_range.mp ht)) hp
      (mul_inv_cancel₀ hp.ne')
  have hs := sum_le_sum h
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_range_sub' (fun t => ‖x t - u‖^2),
    sum_const, card_range, nsmul_eq_mul, h0, zero_sub, norm_neg] at hs
  have hu2 : ‖u‖ ^ 2 - ‖x T - u‖ ^ 2 ≤ R^2 :=
    (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) hr 2)
  have he : η⁻¹ * R^2 + T * (η * G^2) = 2 * (R * G * √T) := by
    have ht : 0 < √(T : ℝ) := by positivity
    unfold η
    field_simp
    nlinarith only [sq_sqrt (show 0 ≤ (T : ℝ) by positivity)]
  linarith only [he, hs, mul_le_mul_of_nonneg_left hu2 (inv_nonneg.mpr hp.le)]

/-- 8.5. One iteration asks for a constraint of largest residual. -/
def worst {I : Type*} [Fintype I] [Nonempty I] (A : I → E) (b : I → ℝ) (z : E) : I :=
  (exists_max_image univ (fun i => inner ℝ (A i) z - b i) univ_nonempty).choose

theorem worst_spec {I : Type*} [Fintype I] [Nonempty I]
    (A : I → E) (b : I → ℝ) (z : E) (i : I) :
    inner ℝ (A i) z - b i ≤ inner ℝ (A (worst A b z)) z - b (worst A b z) :=
  (exists_max_image univ (fun i => inner ℝ (A i) z - b i)
    univ_nonempty).choose_spec.2 i (mem_univ _)

/-- The pure response is optimal even against all mixed deviations. -/
theorem worst_mixed {I : Type*} [Fintype I] [Nonempty I]
    (A : I → E) (b : I → ℝ) (z : E) {p : I → ℝ} (hp : InSimplex p) :
    (∑ i, p i * (inner ℝ (A i) z - b i)) ≤
      inner ℝ (A (worst A b z)) z - b (worst A b z) :=
  (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (worst_spec A b z i) (hp.1 i))).trans_eq
    (by rw [← sum_mul,hp.2,one_mul])

def residualPlay {I : Type*} [Fintype I] [Nonempty I] (A : I → E) (b : I → ℝ)
    (proj : E → E) (R G : ℝ) (T : ℕ) : ℕ → E :=
  ogd proj 0 (fun _ => R / (G * √T)) (fun _ z => A (worst A b z))

theorem residual_bound {I : Type*} [Fintype I] [Nonempty I]
    (A : I → E) (b : I → ℝ) (proj : E → E)
    (hp : ∀ w, IsProjection K w (proj w)) (hK : Convex ℝ K) (hz : (0 : E) ∈ K)
    (hT : 0 < T) (hR : 0 < R) (hG : 0 < G)
    (hu : u ∈ K) (hr : ‖u‖ ≤ R) (hg : ∀ i, ‖A i‖ ≤ G)
    {r : ℝ} (hf : ∀ i, inner ℝ (A i) u - b i ≤ r) :
    let x := residualPlay A b proj R G T
    let z := ∑ t ∈ range T, (T : ℝ)⁻¹ • x t
    z ∈ K ∧ ∀ i, inner ℝ (A i) z - b i ≤ r + R*G/√T := by
  intro x z
  let g := fun t => A (worst A b (x t))
  have run : IsOGDRun K T (fun _ => R / (G * √T)) x g :=
    ogd_isRun hp hz T _ (fun _ w => A (worst A b w))
  have hw : (∑ _t ∈ range T, (T : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  refine ⟨hK.sum_mem (fun _ _ => by positivity) hw
    (fun t h => run.mem t (mem_range.mp h).le), ?_⟩
  intro i
  have hstep (t : ℕ) :
      inner ℝ (A i) (x t) ≤ inner ℝ (g t) (x t - u) + (r + b i) := by
    rw [inner_sub_right]
    unfold g
    linarith only [worst_spec A b (x t) i, hf (worst A b (x t))]
  have hs := sum_le_sum (s := range T) (fun t _ => hstep t)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  have hreg := fixed_step hK hT hR hG hu hr rfl run (fun _ _ => hg _)
  have ht : 0 < (T : ℝ) := by positivity
  have hq : R*G/√T * T = R*G*√T := by
    rw [← sq_sqrt ht.le] -- simplify the two copies of the positive square root
    rw [sqrt_sq (by positivity)]
    field_simp
  simp only [z, inner_sum, real_inner_smul_right, ← div_eq_inv_mul, ← sum_div]
  rw [sub_le_iff_le_add, div_le_iff₀ ht]
  linarith only [hs,hreg,hq]

open LeanOCO.Chapter07

def psdBudget (ι : Type*) [Fintype ι] (R : ℝ) : Set (FrobeniusMatrix ι) :=
  {X | (squareMatrix X).PosSemidef ∧ (∑ i, X (i,i)) ≤ R}

theorem budget_convex (ι : Type*) [Fintype ι] (R : ℝ) : Convex ℝ (psdBudget ι R) := by
  rintro X ⟨hx,tx⟩ Y ⟨hy,ty⟩ a b ha hb hab
  constructor
  · exact (hx.smul ha).add (hy.smul hb)
  · change ∑ i, (a * X (i,i) + b * Y (i,i)) ≤ R
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left tx ha)
      (mul_le_mul_of_nonneg_left ty hb)).trans_eq (by rw [← add_mul,hab,one_mul])

/-- Put the target cost in the constraint list. The averaged response
is feasible up to ε/2 after (2RG/ε)^2 rounds whenever the target is feasible. -/
theorem sdp_feasible {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι] [Nonempty ι]
    (A : I → FrobeniusMatrix ι) (b : I → ℝ)
    {proj : FrobeniusMatrix ι → FrobeniusMatrix ι}
    (hp : ∀ w, IsProjection (psdBudget ι R) w (proj w))
    {U : FrobeniusMatrix ι} (hu : U ∈ psdBudget ι R)
    (hf : ∀ i, inner ℝ (A i) U ≤ b i) (hg : ∀ i, ‖A i‖ ≤ G)
    {ε : ℝ} (hR : 0 < R) (hG : 0 < G) (he : 0 < ε) (hT : 0 < T)
    (ht : (2*R*G/ε)^2 ≤ T) :
    let X := residualPlay A b proj R G T
    let Z := ∑ t ∈ range T, (T : ℝ)⁻¹ • X t
    Z ∈ psdBudget ι R ∧ ∀ i, inner ℝ (A i) Z - b i ≤ ε/2 := by
  have h0 : (0 : FrobeniusMatrix ι) ∈ psdBudget ι R := by
    refine ⟨Matrix.PosSemidef.zero, ?_⟩
    simpa using hR.le
  have hr : ‖U‖ ≤ R :=
    (traceHull_norm_le hu.1.trace_nonneg (mem_traceHull_of_posSemidef hu.1 rfl)).trans hu.2
  obtain ⟨hm,hl⟩ := residual_bound A b proj hp (budget_convex ι R) h0 hT hR hG
    hu hr hg (r := 0) (fun i => sub_nonpos.mpr (hf i))
  refine ⟨hm,fun i => (hl i).trans ?_⟩
  have hm' := sqrt_le_sqrt ht
  rw [sqrt_sq (by positivity),div_le_iff₀ he] at hm'
  rw [zero_add, div_le_iff₀ (by positivity)]
  linarith only [hm']

/-- Last step of the bisection proof. The accepted upper endpoint need
not bound the optimum. The rejection certificate at the lower one suffices. -/
theorem bisection_cost {lo hi opt cost ε : ℝ} (hl : lo ≤ opt) (hw : hi - lo ≤ ε/2)
    (hc : cost - hi ≤ ε/2) : cost ≤ opt + ε := by
  linarith


/-- With tolerance, accepting a target below the optimum is possible.
The bisection procedure only needs a one-sided test. -/
def bracket (test : ℝ → Prop) (lo hi : ℝ) : ℕ → ℝ × ℝ
  | 0 => (lo,hi)
  | k+1 =>
    let p := bracket test lo hi k
    let mid := (p.1+p.2)/2
    if test mid then (p.1,mid) else (mid,p.2)

theorem bracket_spec {test : ℝ → Prop} {lo hi opt : ℝ} (k : ℕ)
    (hl : lo ≤ opt) (hu : opt ≤ hi) (ht : ∀ s, opt ≤ s → test s) :
    let p := bracket test lo hi k
    p.1 ≤ opt ∧ test p.2 ∧ (p.2 - p.1) * 2^k = hi - lo := by
  induction k with
  | zero => exact ⟨hl,ht _ hu,by simp [bracket]⟩
  | succ k ih =>
    let p := bracket test lo hi k
    obtain ⟨hl',ht',hw⟩ : p.1 ≤ opt ∧ test p.2 ∧ (p.2 - p.1)*2^k = hi-lo := ih
    rw [bracket]
    by_cases hm : test ((p.1+p.2)/2)
    · simp only [← show p = bracket test lo hi k from rfl,ite_eq_left hm]
      exact ⟨hl',hm,by rw [pow_succ,← hw]; ring⟩
    · simp only [← show p = bracket test lo hi k from rfl,ite_eq_right hm]
      exact ⟨(lt_of_not_ge (mt (ht _) hm)).le,ht',by rw [pow_succ,← hw]; ring⟩

end Optimization

section Semidefinite

open LeanOCO.Chapter07

variable {I ι : Type*} [Fintype I] [Fintype ι] [Nonempty ι]
    {T : ℕ} {R G : ℝ}

theorem budget_closed (ι : Type*) [Fintype ι] (R : ℝ) : IsClosed (psdBudget ι R) := by
  have hm : Continuous (squareMatrix : FrobeniusMatrix ι → Matrix ι ι ℝ) :=
    continuous_matrix fun i j => PiLp.continuous_apply 2 _ (i,j)
  have ht : Continuous (fun x : FrobeniusMatrix ι => ∑ i, x (i,i)) :=
    continuous_finsetSum _ (fun i _ => PiLp.continuous_apply 2 _ (i,i))
  exact (Matrix.posSemidef_is_closed.preimage hm).inter (isClosed_le ht continuous_const)

theorem budget_projector (ι : Type*) [Fintype ι] {R : ℝ} (hR : 0 ≤ R) :
    ∃ proj : FrobeniusMatrix ι → FrobeniusMatrix ι, ∀ w, IsProjection (psdBudget ι R) w (proj w) := by
  have h0 : (0 : FrobeniusMatrix ι) ∈ psdBudget ι R := by
    refine ⟨Matrix.PosSemidef.zero,?_⟩
    simpa using hR
  exact ⟨projection ⟨0,h0⟩ (budget_closed ι R) (budget_convex ι R), projection_spec ⟨0,h0⟩ (budget_closed ι R) (budget_convex ι R)⟩

/-- One feasibility call. The last constraint controls the objective. -/
def trial (A : I → FrobeniusMatrix ι) (b : I → ℝ) (C : FrobeniusMatrix ι)
    (proj : FrobeniusMatrix ι → FrobeniusMatrix ι) (R G : ℝ) (T : ℕ)
    (s : ℝ) : FrobeniusMatrix ι :=
  ∑ t ∈ range T, (T : ℝ)⁻¹ • residualPlay
    (Sum.elim A (fun _ : Unit => C)) (Sum.elim b (fun _ => s)) proj R G T t

def passes (A : I → FrobeniusMatrix ι) (b : I → ℝ) (C : FrobeniusMatrix ι)
    (ε : ℝ) (Y : ℝ → FrobeniusMatrix ι) (s : ℝ) : Prop :=
  (∀ i, inner ℝ (A i) (Y s) - b i ≤ ε/2) ∧ inner ℝ C (Y s) - s ≤ ε/2

/-- 8.5. Given feasible comparator U, the saved iterate satisfies all
constraints up to ε/2 and costs at most ε above U. Neither the comparator
nor its cost is an input to the algorithm. The k bisections and one initial
check each use T projections and T scans of the augmented constraint list. -/
theorem sdp_bisection (A : I → FrobeniusMatrix ι) (b : I → ℝ) (C : FrobeniusMatrix ι)
    {proj : FrobeniusMatrix ι → FrobeniusMatrix ι}
    (hp : ∀ w, IsProjection (psdBudget ι R) w (proj w))
    {U : FrobeniusMatrix ι} (hu : U ∈ psdBudget ι R)
    (hf : ∀ i, inner ℝ (A i) U ≤ b i) (hg : ∀ i, ‖A i‖ ≤ G) (hc : ‖C‖ ≤ G)
    {ε : ℝ} (hR : 0 < R) (hG : 0 < G) (he : 0 < ε) (hT : 0 < T)
    (ht : (2*R*G/ε)^2 ≤ T) {k : ℕ} (hk : 4*R*G ≤ ε*2^k) :
    let Y := trial A b C proj R G T
    let s := (bracket (passes A b C ε Y) (-(R*G)) (R*G) k).2
    Y s ∈ psdBudget ι R ∧ (∀ i, inner ℝ (A i) (Y s) - b i ≤ ε/2) ∧
      inner ℝ C (Y s) ≤ inner ℝ C U + ε := by
  intro Y s
  let M := Sum.elim A (fun _ : Unit => C)
  let rhs (z : ℝ) := Sum.elim b (fun _ : Unit => z)
  have hm : ∀ i, ‖M i‖ ≤ G := by
    rintro (i|⟨⟩)
    · exact hg i
    · exact hc
  have haf (z : ℝ) (hz : inner ℝ C U ≤ z) : passes A b C ε Y z := by
    have hf' : ∀ i, inner ℝ (M i) U ≤ rhs z i := by
      rintro (i|⟨⟩)
      · exact hf i
      · exact hz
    have hw := (sdp_feasible M (rhs z) hp hu hf' hm hR hG he hT ht).2
    exact ⟨fun i => hw (.inl i), hw (.inr ())⟩
  have hr : ‖U‖ ≤ R :=
    (traceHull_norm_le hu.1.trace_nonneg (mem_traceHull_of_posSemidef hu.1 rfl)).trans hu.2
  have hcost : |inner ℝ C U| ≤ R*G :=
    (abs_real_inner_le_norm C U).trans
      ((mul_le_mul hc hr (norm_nonneg _) hG.le).trans_eq (mul_comm _ _))
  obtain ⟨hl,hh⟩ := abs_le.mp hcost
  obtain ⟨hlo,⟨hv,hc'⟩,hw⟩ := bracket_spec k hl hh haf
  refine ⟨?_,hv,bisection_cost hlo ?_ hc'⟩
  · have h0 : (0 : FrobeniusMatrix ι) ∈ psdBudget ι R := by
      refine ⟨Matrix.PosSemidef.zero,?_⟩
      simpa using hR.le
    have hsum : (∑ _t ∈ range T, (T : ℝ)⁻¹) = 1 := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
    have run := ogd_isRun hp h0 T (fun _ => R/(G*√T))
      (fun _ z => M (worst M (rhs s) z))
    exact (budget_convex ι R).sum_mem (fun _ _ => by positivity) hsum
      (fun t h => run.mem t (mem_range.mp h).le)
  · apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2^k by positivity)
    linarith only [hk,hw]


end Semidefinite

section LowerBound

variable {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X] {m : ℕ}

/-- The law of the output table models even a learner using a continuous
random seed, since the domain and the space of binary tables are finite. -/
def outputLoss (A : (Fin m → X × Bool) → Law (X → Bool)) (C : X → Bool)
    (s : Fin m → X) : ℝ :=
  (A (fun i => (s i, C (s i)))).avg (error C)

/-- 9.1. Pairing labels unseen by the learner works for arbitrary output
laws. This extends the deterministic pairing in LeanOCO.Chapter09.NoFreeLunch. -/
theorem paired_loss (A : (Fin m → X × Bool) → Law (X → Bool)) (s : Fin m → X) :
    (1 - (m : ℝ) / Fintype.card X) / 2 ≤
      (uniform (X → Bool)).avg (fun C => outputLoss A C s) := by
  let P := uniform X
  let Q := uniform (X → Bool)
  let seen := fun x => ∃ i, s i = x
  let flip := fun (C : X → Bool) (x : X) => if seen x then C x else !(C x)
  have hf : Function.Involutive flip := by
    intro C
    funext x
    by_cases h : seen x <;> simp [flip,h]
  have hseen : P.prob seen ≤ (m : ℝ) / Fintype.card X := by
    refine (P.union_bound (fun i x => s i = x)).trans_eq ?_
    have point (i : Fin m) : P.prob (fun x => s i = x) = (Fintype.card X : ℝ)⁻¹ := by
      simp [P,uniform,Law.prob,Law.avg,ind]
    simp only [point,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv]
  have paired (C : X → Bool) :
      1 - (m : ℝ) / Fintype.card X ≤ outputLoss A C s + outputLoss A (flip C) s := by
    have hlabel : (fun i => (s i, flip C (s i))) = fun i => (s i, C (s i)) := by
      funext i
      simp [flip,show seen (s i) from ⟨i,rfl⟩]
    let μ := A (fun i => (s i, C (s i)))
    unfold outputLoss
    rw [hlabel,← Law.avg_add]
    refine (sub_le_sub_left hseen 1).trans ?_
    rw [← Law.prob_not]
    refine (μ.avg_const _).symm.le.trans (μ.avg_mono ?_)
    intro h
    unfold error
    rw [Law.prob,Law.prob,Law.prob,← Law.avg_add]
    apply P.avg_mono
    intro x
    by_cases hx : seen x
    · by_cases he : h x = C x <;> simp [ind,hx,flip,he]
    · cases he : h x <;> cases hc : C x <;> simp [ind,hx,flip,hc]
  have he : Q.avg (fun C => outputLoss A (flip C) s) =
      Q.avg (fun C => outputLoss A C s) :=
    Equiv.sum_comp hf.toPerm (fun C => Q.mass C * outputLoss A C s)
  have h := Q.avg_mono paired
  rw [Law.avg_add,Law.avg_const,he] at h
  change _ ≤ Q.avg _
  linarith

theorem randomized_no_free_lunch (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ A : (Fin m → Fin (n+1) × Bool) → Law (Fin (n+1) → Bool),
      ∃ C : Fin (n+1) → Bool, error C C = 0 ∧ 1/2 - ε ≤
        (iid (uniform (Fin (n+1))) m).avg (outputLoss A C) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((m : ℝ) / (2 * ε))
  refine ⟨n,fun A => ?_⟩
  let P := iid (uniform (Fin (n+1))) m
  let Q := uniform (Fin (n+1) → Bool)
  have hs := P.avg_mono (paired_loss A)
  rw [Law.avg_const, Law.avg_comm P Q (fun s C => outputLoss A C s), Fintype.card_fin] at hs
  obtain ⟨C, -, hmax⟩ := exists_max_image univ (fun C => P.avg (outputLoss A C)) univ_nonempty
  refine ⟨C,by simp [error,Law.prob,ind],le_trans ?_ (hs.trans ?_)⟩
  · have hm : (m : ℝ) / (↑(n+1 : ℕ) : ℝ) ≤ 2 * ε := by
      rw [div_le_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
      rw [div_lt_iff₀ (by positivity)] at hn
      linarith
    linarith
  · exact (Q.avg_mono (fun c => hmax c (mem_univ c))).trans_eq (Q.avg_const _)

end LowerBound

section Noise

variable {X H : Type*} [Fintype X]

/-- 9.2. Risk of *any* binary predictor under independent label replacement. -/
theorem replacement_risk (p : Law X) (eval : H → X → Bool) (u h : H)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    risk (noisy p (eval u) ρ hρ) (binaryLoss eval) h =
      (1 - ρ) * p.prob (fun x => eval h x ≠ eval u x) + ρ/2 := by
  unfold risk
  have hconst : ρ/2 = p.avg (fun _ => ρ/2) := (p.avg_const _).symm
  conv_rhs => rw [hconst,Law.prob,← Law.avg_mul,← Law.avg_add]
  unfold Law.avg
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro x _
  cases hu : eval u x <;> cases hh : eval h x <;>
    simp [noisy,binaryLoss,ind,hu,hh] <;> ring_nf <;> simp

/-- No knowledge of the noise parameter enters the learning algorithm. -/
theorem replacement_pac [Fintype H] [Nonempty H] (p : Law X) (eval : H → X → Bool) (u : H)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {T : ℕ} (hT : 0 < T)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hs : 8 * log (Fintype.card H / δ) / ε^2 ≤ T) :
    let q := noisy p (eval u) ρ hρ
    1-δ ≤ (iid q T).prob (fun s =>
      risk q (binaryLoss eval) (erm (binaryLoss eval) T s) ≤ ρ/2+ε) := by
  intro q
  have hb := label_noise p eval u hρ hT he hd hs
  have h := sub_le_sub_left hb 1
  rw [← Law.prob_not] at h
  simpa only [not_lt] using h

/-- 9.3. A bound on each population loss and each observation is enough
to control the actual partial sum increment for every realization. -/
theorem cumulative_increment (p : Law X) (loss : H → X → ℝ) (h : ℕ → H) (z : ℕ → X)
    (hb : ∀ a x, loss a x ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    let S := fun n => ∑ i ∈ range n, (risk p loss (h i) - loss (h i) (z i))
    |S (t+1) - S t| ≤ 1 := by
  intro S
  unfold S
  rw [sum_range_succ, add_sub_cancel_left]
  exact gap_increment p (h t) (hb _) _

end Noise


section GeneralLaw

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- 9.2 without any finiteness restriction on inputs. For the clean
concept u, an error requires both a replacement and a disagreement
of the fresh fair bit with the clean label. For each h the error
indicators are independent across the sample and have common risk. -/
theorem general_replacement [Fintype H] [Nonempty H] {T : ℕ} (hT : 0 < T)
    (err : H → Fin T → Set Ω) (L : H → ℝ)
    (hmeas : ∀ h t, MeasurableSet (err h t))
    (hi : ∀ h, iIndepFun (fun t => (err h t).indicator (1 : Ω → ℝ)) μ)
    (hdist : ∀ h t, μ.real (err h t) = L h)
    (u : H) (replace mismatch : Set Ω)
    (herr : err u ⟨0,hT⟩ = replace ∩ mismatch)
    (hind : IndepSet replace mismatch μ) {ρ : ℝ} (hρ : μ.real replace = ρ)
    (hfair : μ.real mismatch = 1/2)
    (a : Ω → H) (ha : ∀ ω h, (∑ t, (err (a ω) t).indicator (1 : Ω → ℝ) ω) ≤
      ∑ t, (err h t).indicator (1 : Ω → ℝ) ω)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hs : 8 * log (2 * Fintype.card H / δ) / ε^2 ≤ T) :
    μ.real {ω | ρ/2 + ε < L (a ω)} ≤ δ := by
  have hu : L u = ρ/2 := by
    rw [← hdist u ⟨0,hT⟩,herr,← hρ]
    have hi' : μ.real (replace ∩ mismatch) = μ.real replace * μ.real mismatch := by
      simp only [measureReal_def,hind.measure_inter_eq_mul,ENNReal.toReal_mul]
    rw [hi',hfair]
    ring
  let X := fun h t => (err h t).indicator (1 : Ω → ℝ)
  have hm (h : H) (t : Fin T) : AEMeasurable (X h t) μ :=
    (measurable_const.indicator (hmeas h t)).aemeasurable
  have hb (h : H) (t : Fin T) : ∀ᵐ ω ∂μ, X h t ω ∈ Set.Icc (0 : ℝ) 1 := by
    apply Filter.Eventually.of_forall
    intro ω
    by_cases hω : ω ∈ err h t <;> simp [X,hω]
  have hl (h : H) (t : Fin T) : (∫ ω, X h t ω ∂μ) = L h :=
    (integral_indicator_one (hmeas h t)).trans (hdist h t)
  refine le_trans (measureReal_mono ?_)
    (measure_erm_confidence X L hi hm hb hl hT a ha he hd hs)
  exact fun ω hω => ⟨u, by rw [hu]; exact hω⟩

/-- 9.3. The population minus observation bound also holds almost surely
on any probability space, with no finite-support assumption. -/
theorem general_increment (f : Ω → ℝ) (hi : Integrable f μ)
    (hb : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ, |(∫ z, f z ∂μ) - f ω| ≤ 1 := by
  have hl : 0 ≤ ∫ z, f z ∂μ := integral_nonneg_of_ae (hb.mono fun _ h => h.1)
  have hu : (∫ z, f z ∂μ) ≤ 1 := by
    have h := integral_mono_ae hi (integrable_const (1 : ℝ)) (hb.mono fun _ h => h.2)
    simpa using h
  filter_upwards [hb] with ω hw
  exact abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩

end GeneralLaw

section HingeRisk

open Metric LeanOCO.Chapter02.SVM

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℕ} {B : ℝ} {v : Z → E} {proj : E → E}

/-- 9.4. The signed example v contains the label. At the kink choose zero. -/
def subgradient (v w : E) : E := if inner ℝ v w < 1 then -v else 0

theorem hinge_subgradient (v w u : E) :
    hinge v w - hinge v u ≤ inner ℝ (subgradient v w) (w-u) := by
  unfold subgradient hinge
  split
  · next h =>
    rw [inner_neg_left, inner_sub_right, max_eq_right (sub_nonneg.mpr h.le)]
    linarith only [le_max_right 0 (1 - inner ℝ v u)]
  · next h =>
    rw [inner_zero_left, max_eq_left (sub_nonpos.mpr (not_lt.mp h))]
    exact sub_nonpos.mpr (le_max_left _ _)

def centered (B : ℝ) (v : Z → E) (w : E) (z : Z) : ℝ :=
  (hinge (v z) w - 1 + B) / (2 * B)

theorem centered_mem (hB : 0 < B) (hv : ∀ z, ‖v z‖ ≤ 1) (w : E)
    (hw : w ∈ closedBall 0 B) (z : Z) : centered B v w z ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : ‖w‖ ≤ B := by simpa [mem_closedBall] using hw
  have hi := (abs_real_inner_le_norm (v z) w).trans
    (mul_le_of_le_one_left (norm_nonneg w) (hv z))
  obtain ⟨hl,hu⟩ := abs_le.mp (hi.trans hn)
  unfold centered hinge
  refine ⟨div_nonneg ?_ (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
  · linarith only [hu,le_max_right 0 (1 - inner ℝ (v z) w)]
  · have hmax : max 0 (1 - inner ℝ (v z) w) ≤ 1 + B :=
      max_le (by positivity) (by linarith only [hl])
    linarith only [hmax]

theorem centered_convex (hB : 0 < B) (v : Z → E) (z : Z) :
    ConvexOn ℝ (closedBall (0 : E) B) (fun w => centered B v w z) := by
  refine ⟨convex_closedBall _ _, ?_⟩
  intro x _ y _ a b ha hb hab
  let w := a • x + b • y
  have h0 : a • (w - x) + b • (w - y) = 0 := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
    exact sub_self w
  have hs := add_le_add (mul_le_mul_of_nonneg_left (hinge_subgradient (v z) w x) ha)
    (mul_le_mul_of_nonneg_left (hinge_subgradient (v z) w y) hb)
  rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,h0,inner_zero_right] at hs
  simp only [centered,smul_eq_mul,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change hinge (v z) w - 1 + B ≤ _
  linarith only [hs,hab,congrArg (fun t : ℝ => t * (hinge (v z) w + B)) hab]

def hingePath (B : ℝ) (v : Z → E) (proj : E → E) (s : Fin T → Z) : ℕ → E :=
  ogd proj 0 (fun _ => B / √T) (fun t => subgradient (Hinge.feature v s t))

def hingePlay (B : ℝ) (v : Z → E) (proj : E → E) (t : Fin T) (s : Fin T → Z) : E :=
  hingePath B v proj s t.val

theorem hinge_adapted (B : ℝ) (v : Z → E) (proj : E → E) :
    Predictable (hingePlay (T := T) B v proj) := by
  intro t s s' h
  have eq (n : ℕ) (hn : n ≤ t.val) : hingePath B v proj s n = hingePath B v proj s' n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn' : n < T := lt_trans (show n < t.val from hn) t.isLt
      have hf : Hinge.feature v s n = Hinge.feature v s' n := by
        simp only [Hinge.feature, dite_eq_left hn', h ⟨n,hn'⟩ (show n < t.val from hn)]
      have hp := ih (Nat.le_of_succ_le hn)
      unfold hingePath at hp ⊢
      simp only [ogd, hp, hf]
  exact eq t.val le_rfl

theorem hinge_run (hB : 0 < B) (hp : ∀ w, IsProjection (closedBall 0 B) w (proj w))
    (v : Z → E) (s : Fin T → Z) :
    IsOGDRun (closedBall 0 B) T (fun _ => B / √T) (hingePath B v proj s)
      (fun t => subgradient (Hinge.feature v s t) (hingePath B v proj s t)) :=
  ogd_isRun hp (mem_closedBall_self hB.le) T _ (fun t => subgradient (Hinge.feature v s t))

theorem hinge_regret (hB : 0 < B) (hv : ∀ z, ‖v z‖ ≤ 1)
    (hp : ∀ w, IsProjection (closedBall 0 B) w (proj w))
    {u : E} (hu : u ∈ closedBall 0 B) (hT : 0 < T) (s : Fin T → Z) :
    (∑ t, (Hinge.loss v (hingePlay B v proj t s) (s t) - Hinge.loss v u (s t))) ≤ B * √T := by
  let x := hingePath B v proj s
  let g := fun t => subgradient (Hinge.feature v s t) (x t)
  have hn : ‖u‖ ≤ B := by simpa [mem_closedBall] using hu
  have run : IsOGDRun (closedBall 0 B) T (fun _ => B / (1 * √T)) x g := by
    simp only [one_mul]
    exact hinge_run hB hp v s
  have hg : ∀ t < T, ‖g t‖ ≤ 1 := by
    intro t ht
    unfold g subgradient
    split
    · rw [norm_neg,Hinge.feature,dite_eq_left ht]
      exact hv _
    · simp
  have h := fixed_step (convex_closedBall _ _) hT hB zero_lt_one hu hn rfl run hg
  rw [← Fin.sum_univ_eq_sum_range, mul_one] at h
  refine le_trans (sum_le_sum ?_) h
  intro t _
  have hfeat : Hinge.feature v s t.val = v (s t) := by rw [Hinge.feature,dite_eq_left t.isLt]
  unfold g
  rw [hfeat]
  exact hinge_subgradient _ _ _

theorem hinge_size {ε δ : ℝ} (hB : 0 < B) (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hT : 0 < T) (hs : 128 * B^2 * log (2/δ) / ε^2 ≤ T) :
    B * √T / (2*B) / T ≤ ε / (2*B) / 2 ∧ 32 * log (2/δ) / (ε / (2*B))^2 ≤ T := by
  have hl : 1/2 ≤ log (2/δ) := by
    have hr : 2 ≤ 2/δ := (le_div_iff₀ hd).mpr (by linarith)
    have hm := log_le_log (by norm_num : (0 : ℝ) < 2) hr
    have hz := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1/2 by norm_num)
    rw [one_div, log_inv] at hz
    linarith
  constructor
  · have hm : (2*B/ε)^2 ≤ T := by
      rw [div_pow]
      refine le_trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) hs
      nlinarith only [sq_nonneg B,mul_le_mul_of_nonneg_left hl (sq_nonneg B)]
    have ht := sqrt_le_sqrt hm
    rw [sqrt_sq (by positivity),div_le_iff₀ he] at ht
    have ht' := mul_le_mul_of_nonneg_right ht (sqrt_nonneg (T : ℝ))
    rw [mul_right_comm _ ε,← sq,sq_sqrt (by positivity)] at ht'
    field_simp
    linarith only [ht']
  · exact le_trans (le_of_eq (by field_simp; ring)) hs

/-- 9.4. Projected OGD with the guide's constant learning rate, averaged
pre-update decisions, and the centered hinge scale. The required sample
size remains quadratic in the radius even when the radius is below one. -/
theorem hinge_pac [Fintype Z] (p : Law Z) (hB : 0 < B) (hv : ∀ z, ‖v z‖ ≤ 1)
    (hp : ∀ w, IsProjection (closedBall 0 B) w (proj w))
    {u : E} (hu : u ∈ closedBall 0 B) (hT : 0 < T)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : 128 * B^2 * log (2/δ) / ε^2 ≤ T) :
    (∀ s : Fin T → Z, batch (hingePlay B v proj) s ∈ closedBall 0 B) ∧
    (iid p T).prob (fun s =>
      risk p (Hinge.loss v) u + ε < risk p (Hinge.loss v) (batch (hingePlay B v proj) s)) ≤ δ := by
  have hm (t : Fin T) (s : Fin T → Z) : hingePlay B v proj t s ∈ closedBall 0 B :=
    (hinge_run hB hp v s).mem t.val t.isLt.le
  refine ⟨batch_mem (x := hingePlay B v proj) (convex_closedBall _ _) hT hm,?_⟩
  have hg (s : Fin T → Z) :
      ∑ t, (centered B v (hingePlay B v proj t s) (s t) - centered B v u (s t)) ≤
        B * √T / (2*B) := by
    simp only [centered, ← sub_div,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,← sum_div]
    exact div_le_div_of_nonneg_right (hinge_regret hB hv hp hu hT s) (by positivity)
  obtain ⟨hr,hsize⟩ := hinge_size hB he hd hd' hT hs
  have hs' := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log (show 0 < 1/δ by positivity)
      (div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 2 by norm_num) hd.le))
      (show (0 : ℝ) ≤ 32 by norm_num)) (sq_nonneg _)).trans hsize
  have hc := online_confidence (ε := ε / (2*B)) p (centered B v) (hinge_adapted B v proj) hm
    (centered_convex hB v) (centered_mem hB hv) hu hT hg (by positivity) hd hr hs'
  refine le_trans (Law.prob_mono _ ?_) hc
  intro s h
  have eq (w : E) : risk p (centered B v) w = (risk p (Hinge.loss v) w - 1 + B) / (2*B) := by
    unfold risk
    change p.avg (fun z => (Hinge.loss v w z - 1 + B)/(2*B)) = _
    simp only [div_eq_inv_mul,Law.avg_mul,Law.avg_add,Law.avg_sub,Law.avg_const]
  rw [eq, eq, ← add_div]
  exact div_lt_div_of_pos_right (by linarith only [h]) (by positivity)


/-- A single-pass implementation of the algorithm. The two stored vectors
are the current iterate and the sum of the previous iterates. -/
def hingeStream (B : ℝ) (v : Z → E) (proj : E → E) (s : Fin T → Z) : ℕ → E × E
  | 0 => (0,0)
  | t+1 =>
    let pair := hingeStream B v proj s t
    let g := subgradient (Hinge.feature v s t) pair.1
    (proj (pair.1 - (B/√T) • g),pair.2 + pair.1)

theorem stream_output (B : ℝ) (v : Z → E) (proj : E → E) (s : Fin T → Z) :
    (T : ℝ)⁻¹ • (hingeStream B v proj s T).2 = batch (hingePlay B v proj) s := by
  have hh (n : ℕ) : hingeStream B v proj s n =
      (hingePath B v proj s n, ∑ t ∈ range n, hingePath B v proj s t) := by
    induction n with
    | zero => simp only [hingeStream,hingePath,ogd,range_zero,sum_empty]
    | succ n ih =>
      rw [hingeStream,ih,sum_range_succ]
      simp only [hingePath,ogd]
  simp only [hh,← Fin.sum_univ_eq_sum_range,smul_sum,batch,hingePlay]

omit [InnerProductSpace ℝ E] in
theorem zero_radius (L : E → ℝ) (u : E) (hu : u ∈ closedBall (0 : E) 0) :
    L 0 = L u := by
  have h : u = 0 := by simpa using hu
  rw [h]

open MeasureTheory
open scoped MeasureTheory

/-- Risk normalization for the general sampling-space theorem. -/
def normalized (B : ℝ) (L : E → ℝ) (w : E) := (L w - 1 + B)/(2*B)

/-- Observations are padded by their population value beyond the horizon.
Thus the martingale assumptions concern only the T actual observations. -/
def observed (B : ℝ) (v : Z → E) (L : E → ℝ) {Ω : Type*}
    (s : Ω → Fin T → Z) (t : ℕ) (ω : Ω) (w : E) :=
  if h : t < T then centered B v w (s ω ⟨t,h⟩) else normalized B L w

/-- The general-law statement uses exactly the two bounded, conditionally
centered sampling gaps of Theorem 9.5. No cardinality assumption on Z or Ω.
The finite-law version above derives this transfer from i.i.d. data directly. -/
theorem general_hinge_pac {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    (s : Ω → Fin T → Z) (hB : 0 < B) (hv : ∀ z, ‖v z‖ ≤ 1)
    (hp : ∀ w, IsProjection (closedBall 0 B) w (proj w))
    {u : E} (hu : u ∈ closedBall 0 B) (hT : 0 < T)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : 128 * B^2 * log (2/δ) / ε^2 ≤ T)
    (L : E → ℝ) (hc : ConvexOn ℝ (closedBall 0 B) L)
    (hx : SamplingGap μ F (fun t ω =>
      normalized B L (hingePath B v proj (s ω) t) -
      observed B v L s t ω (hingePath B v proj (s ω) t)))
    (hg : SamplingGap μ F (fun t ω => normalized B L u - observed B v L s t ω u)) :
    μ.real {ω | L u + ε < L (batch (hingePlay B v proj) (s ω))} ≤ δ := by
  let x := fun ω => hingePath B v proj (s ω)
  have hn : ConvexOn ℝ (closedBall 0 B) (normalized B L) := by
    refine ⟨hc.1,?_⟩
    intro p hp' q hq a b ha hb hab
    have h := hc.2 hp' hq ha hb hab
    simp only [normalized,smul_eq_mul,← mul_div_assoc,← add_div]
    simp only [smul_eq_mul] at h
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [h,hab,congrArg (fun r : ℝ => r * B) hab]
  have hm : ∀ ω t, t < T → x ω t ∈ closedBall 0 B :=
    fun ω t ht => (hinge_run hB hp v (s ω)).mem _ ht.le
  have hr (ω : Ω) :
      (∑ t ∈ range T, (observed B v L s t ω (x ω t) - observed B v L s t ω u)) ≤
        B * √T / (2*B) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [observed,dite_eq_left (Fin.isLt _),centered,← sub_div,
      add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,← sum_div]
    exact div_le_div_of_nonneg_right (hinge_regret hB hv hp hu hT (s ω)) (by positivity)
  obtain ⟨hsmall,hsize⟩ := hinge_size hB he hd hd' hT hs
  have h := measure_online_confidence hn x u (observed B v L s) hm hx hg hr hT hd hd'
    (show 0 < ε / (2*B) by positivity) hsmall hsize
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  change L u + ε < L (batch (hingePlay B v proj) (s ω)) at hω
  have heq : sgdAverage T (x ω) = batch (hingePlay B v proj) (s ω) := by
    simp only [sgdAverage, LeanOptimization.uniformAverage, ← Fin.sum_univ_eq_sum_range,smul_sum,batch,hingePlay,x]
  change normalized B L u + ε/(2*B) < normalized B L (sgdAverage T (x ω))
  rw [heq,normalized,normalized,← add_div]
  exact div_lt_div_of_pos_right (by linarith only [hω]) (by positivity)

end HingeRisk

section Proper

variable {Z H Ω : Type*} [Fintype Z] [Fintype H] [Nonempty H]
  [Fintype Ω] {T : ℕ} [NeZero T]

/-- 9.5. The success probability, including a private learner seed and an
independent output index. The regret comparison is uniform over streams.
Taking Z to be the finite set of zero-one loss tables also accommodates
arbitrary input domains for a full-information learner. -/
theorem proper_success (p : Law Z) (q : Law Ω) (loss : H → Z → ℝ)
    {x : Ω → Fin T → (Fin T → Z) → H} (hx : ∀ ω, Predictable (x ω))
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hr : ∀ (s : Fin T → Z) (u : H),
      q.avg (fun ω => ∑ t, (loss (x ω t s) (s t) - loss u (s t))) ≤
        C * √(T * log (Fintype.card H)))
    (hs : 4 * C^2 * log (Fintype.card H) / ε^2 ≤ T) :
    1/2 ≤ q.avg (fun ω => (iid p T).avg (fun s => (uniform (Fin T)).prob
      (fun t => ∀ v, risk p loss (x ω t s) ≤ risk p loss v + ε))) := by
  have h := random_iterate_rate p q loss hx hC hε hr hs
  have he (ω : Ω) (s : Fin T → Z) :
      (uniform (Fin T)).prob (fun t => ∀ v, risk p loss (x ω t s) ≤ risk p loss v + ε) =
        1 - (uniform (Fin T)).prob (fun t => ∃ v, risk p loss v + ε < risk p loss (x ω t s)) := by
    rw [← Law.prob_not]
    simp only [not_exists,not_lt]
  simp only [he, Law.avg_sub, Law.avg_const]
  linarith only [h]

end Proper


section GeneralProper

open MeasureTheory
open scoped MeasureTheory

/-- 9.5 on a general sample space. The law μ includes the learner's
random seed. The index is independently uniform, so the error probability
is the arithmetic mean of the T failure probabilities. Conditional
unbiasedness is needed only for the observed excess against a fixed
comparator, exactly the fresh-draw property of the reduction. -/
theorem general_proper_success {H Ω : Type*} [Fintype H] [Nonempty H]
    [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ} (F : Filtration ℕ m) (x : Fin T → Ω → H) (obs : Fin T → Ω → H → ℝ)
    (L : H → ℝ) (hm : ∀ t, Measurable (fun ω => L (x t ω)))
    (hi : ∀ t u, Integrable (fun ω => obs t ω (x t ω) - obs t ω u) μ)
    (fresh : ∀ t u, μ[(fun ω => obs t ω (x t ω) - obs t ω u) | F t.val] =ᵐ[μ]
      (fun ω => L (x t ω) - L u))
    {C ε : ℝ} (hC : 0 ≤ C) (he : 0 < ε) (hT : 0 < T)
    (hr : ∀ u, (∫ ω, ∑ t, (obs t ω (x t ω) - obs t ω u) ∂μ) ≤
      C*√(T * log (Fintype.card H)))
    (hs : 4*C^2*log (Fintype.card H)/ε^2 ≤ T) :
    (∑ t, μ.real {ω | ∃ h, L h + ε < L (x t ω)}) / T ≤ 1/2 := by
  obtain ⟨u, -, hmin⟩ := exists_min_image univ L univ_nonempty
  let bad := fun t => {ω | ∃ h, L h + ε < L (x t ω)}
  have hmeas (t : Fin T) : MeasurableSet (bad t) := by
    have eq : bad t = {ω | L u + ε < L (x t ω)} := by
      ext ω
      constructor
      · rintro ⟨h,hh⟩
        exact lt_of_le_of_lt (add_le_add_left (hmin h (mem_univ _)) _) hh
      · intro hh
        exact ⟨u,hh⟩
    rw [eq]
    exact measurableSet_lt measurable_const (hm t)
  let gap := fun t ω => obs t ω (x t ω) - obs t ω u
  have bound (t : Fin T) : μ.real (bad t) * ε ≤ ∫ ω, gap t ω ∂μ := by
    rw [← integral_condExp (F.le t.val),← smul_eq_mul,← integral_indicator_const ε (hmeas t)]
    refine integral_mono_ae ((integrable_const _).indicator (hmeas t)) integrable_condExp ?_
    filter_upwards [fresh t u] with ω hω
    rw [hω]
    by_cases h : ω ∈ bad t
    · rw [Set.indicator_of_mem h]
      obtain ⟨v,hv⟩ := h
      linarith only [hv,hmin v (mem_univ _)]
    · rw [Set.indicator_of_notMem h]
      exact sub_nonneg.mpr (hmin _ (mem_univ _))
  have hsum := sum_le_sum (s := univ) fun t _ => bound t
  rw [← sum_mul,← integral_finsetSum _ (fun t _ => hi t u)] at hsum
  have hl := log_nonneg (show (1 : ℝ) ≤ Fintype.card H by exact_mod_cast Fintype.card_pos)
  have rate : C*√(T * log (Fintype.card H)) ≤ 1/2 * T * ε := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hs
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) T)]
  rw [div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right ((hsum.trans (hr u)).trans rate) he

end GeneralProper

/-- 9.6. Compression into exactly four positions with reconstruction
depending only on the retained labeled points. -/
theorem rectangle_four {m : ℕ} (hm : 4 ≤ m) (s : Fin m → RectExample)
    (target : Rectangle) (ht : ∀ i, (s i).2 ↔ target.contains (s i).1) :
    ∃ I : Finset (Fin m), I.card = 4 ∧
      ∀ i, rectangleHull (s '' (I : Set (Fin m))) (s i).1 ↔ (s i).2 := by
  obtain ⟨I,hi,_,h⟩ := rectangle_compression hm s target ht
  exact ⟨I,hi,h⟩

/-- The all-negative input to the rectangle decoder gives the empty set. -/
theorem rectangle_empty (z : Set RectExample) (h : ∀ a ∈ z, ¬ a.2) (x : ℝ × ℝ) :
    ¬ rectangleHull z x := by
  intro hh
  have hc := hh ⟨1,0,1,0⟩ (fun a ha hp => (h a ha hp).elim)
  obtain ⟨hl,hu,_⟩ := hc
  change (1 : ℝ) ≤ x.1 at hl
  change x.1 ≤ (0 : ℝ) at hu
  linarith

section Halfspaces

open LeanOCO.Chapter09.Hyperplane Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ}

/-- Relabeling and deleting repeated constraints does not change the
minimum-norm decoder. This prevents dependence on any discarded examples. -/
theorem decode_image (s : Fin m → E × Bool) (I : Finset (Fin m)) :
    decode Prod.fst Prod.snd (I.image s) =
      decode (fun i => (s i).1) (fun i => (s i).2) I := by
  have he : (⋂ z ∈ I.image s, constraint Prod.fst Prod.snd z) =
      ⋂ i ∈ I, constraint (fun i => (s i).1) (fun i => (s i).2) i := by
    ext w
    simp only [Set.mem_iInter,Finset.mem_image]
    constructor
    · intro h i hi
      exact h (s i) ⟨i,hi,rfl⟩
    · rintro h z ⟨i,hi,rfl⟩
      exact h i hi
  unfold decode
  simp only [he]

/-- 9.7. Exactly d selected positions suffice even if some labeled
examples repeat. Helly's theorem gives the same support size as the
conic argument in the guide. A zero decoded vector predicts true. -/
theorem halfspace_compression [FiniteDimensional ℝ E] (hm : finrank ℝ E ≤ m)
    (s : Fin m → E × Bool) {w : E}
    (hw : ∀ i, (s i).2 = true ↔ 0 ≤ inner ℝ w (s i).1) :
    ∃ I : Finset (Fin m), I.card = finrank ℝ E ∧
      ∀ i, (s i).2 = true ↔ 0 ≤ inner ℝ (decode Prod.fst Prod.snd (I.image s)) (s i).1 := by
  obtain ⟨I,_,hi,h⟩ := hyperplane_compression (fun i => (s i).1) (fun i => (s i).2)
    (s := univ) (w := w) (fun i _ => hw i)
  refine ⟨I,by simpa only [card_univ,Fintype.card_fin,min_eq_right hm] using hi,?_⟩
  rw [decode_image]
  exact fun i => h i (mem_univ i)

omit [CompleteSpace E] in
theorem normalize_separator {w : E} (hw : w ≠ 0) :
    ‖‖w‖⁻¹ • w‖ = 1 ∧ ∀ x, 0 ≤ inner ℝ (‖w‖⁻¹ • w) x ↔ 0 ≤ inner ℝ w x := by
  have h := norm_pos_iff.mpr hw
  constructor
  · rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
  · intro x
    rw [real_inner_smul_left, mul_nonneg_iff_of_pos_left (inv_pos.mpr h)]

end Halfspaces

end OCOSolutions.Games
