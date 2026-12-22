module

public import LeanOptimization.OnlineControl.PolePlacement
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Real observer gains for prescribed complex poles

Hazan and Singh, *Introduction to Online Control*, Theorem 12.2.
We represent the complex spectrum by the roots of the characteristic
polynomial after extending coefficients to ℂ. Using multisets retains
algebraic multiplicities and allows repeated poles.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.ComplexPoles

open Polynomial
open scoped ComplexConjugate

/-- The product of the linear factors for a conjugation-invariant multiset
has real coefficients. -/
theorem real_polynomial (s : Multiset ℂ) (hc : s.map conj = s) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = s.card ∧
      (p.map Complex.ofRealHom).roots = s := by
  let q := (s.map fun z => X - C z).prod
  have fixed : q.map conj = q := by
    calc
      _ = ((s.map conj).map fun z => X - C z).prod := by
        simp only [q, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_apply,
          Polynomial.map_sub, map_X, map_C]
      _ = q := by rw [hc]
  have real : q ∈ lifts Complex.ofRealHom := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    have h : conj (q.coeff n) = q.coeff n := by rw [← coeff_map, fixed]
    exact ⟨(q.coeff n).re, Complex.conj_eq_iff_re.mp h⟩
  obtain ⟨p, hp⟩ := (mem_lifts _).mp real
  refine ⟨p, monic_of_injective Complex.ofRealHom.injective ?_, ?_, ?_⟩
  · rw [hp]
    exact monic_multisetProd_X_sub_C s
  · rw [← natDegree_map_eq_of_injective Complex.ofRealHom.injective, hp]
    exact natDegree_multiset_prod_X_sub_C_eq_card s
  · rw [hp]
    exact roots_multiset_prod_X_sub_C s

/-- Theorem 12.2. A real gain assigns exactly the requested multiset of
complex poles for any observable real system with any output dimension. -/
theorem place_complex_poles {S Y : Type*} [AddCommGroup S] [Module ℝ S]
    [FiniteDimensional ℝ S] [AddCommGroup Y] [Module ℝ Y]
    (A : Module.End ℝ S) (C : S →ₗ[ℝ] Y)
    (obs : ∀ x, (∀ k < Module.finrank ℝ S, C ((A ^ k) x) = 0) → x = 0)
    (s : Multiset ℂ) (hd : s.card = Module.finrank ℝ S) (hc : s.map conj = s) :
    ∃ L : Y →ₗ[ℝ] S, ((A - L.comp C).charpoly.map Complex.ofRealHom).roots = s := by
  obtain ⟨p, hm, hp, hr⟩ := real_polynomial s hc
  obtain ⟨L, hL⟩ := PolePlacement.place_poles_multi A C obs hm (hp.trans hd)
  exact ⟨L, by rw [hL, hr]⟩

end LeanOptimization.OnlineControl.ComplexPoles
