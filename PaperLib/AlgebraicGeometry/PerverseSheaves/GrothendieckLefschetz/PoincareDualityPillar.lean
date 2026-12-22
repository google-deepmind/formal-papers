module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilPurity
public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import PaperLib.RingTheory.Smooth.RelativeDimension
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Meta.Megatheorem
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Algebra.Field.ZMod

/-!
# Frobenius-Equivariant Poincaré Duality and the Grothendieck–Lefschetz Trace Formula

This module derives the smooth proper equidimensional specialization of $\ell$-adic étale
cohomology — finiteness, cohomological dimension vanishing above $2 d$, the nondegenerate
Tate-twisted Frobenius-equivariant Poincaré duality pairing
$B \colon H^i(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell) \xrightarrow{\sim}
H^{2 d - i}(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell)^*$
satisfying $B(F^* x, F^* y) = |k|^d B(x, y)$, and the Grothendieck–Lefschetz trace formula
(`PaperLib.AlgebraicGeometry.PerverseSheaves.grothendieck_lefschetz_poincare_duality`) — as a
`@[megatheorem_corollary]` from the unified compactly supported $\ell$-adic cohomology theorem
`PaperLib.AlgebraicGeometry.PerverseSheaves.deligne_weil_ii_compact_support_cohomology` in
`WeilPurity.lean`.

This theorem simultaneously implies both:
* `AlgebraicGeometry.grothendieck_lefschetz_trace_formula` (in `GrothendieckLefschetz.lean`),
  deriving Poincaré Betti symmetry $b_{2 d - i} = b_i$ directly from bijectivity of $B$; and
* `AlgebraicGeometry.deligne_weil_theorem` (in `WeilConjectures.lean`), combining the trace
  formula, Dwork–Grothendieck zeta rationality, Deligne Weil II purity, Katz–Messing Galois
  descent, and the Poincaré functional equation $P_i^{\mathrm{rev}}(|k|^d T) = \mathrm{lc}(P_i)
  P_{2 d - i}(T)$ deduced from Frobenius equivariance of $B$.

## Main results

* `grothendieck_lefschetz_poincare_duality`:
  `@[megatheorem_corollary]` theorem establishing finiteness, vanishing above degree `2 * d`,
  Frobenius-equivariant nondegenerate Poincaré duality, and the Grothendieck–Lefschetz trace
  formula on pro-étale $\ell$-adic cohomology of smooth proper varieties over finite fields.
* `grothendieck_lefschetz_poincare_duality_base_case_empty`,
  `grothendieck_lefschetz_poincare_duality_base_case_spec_field_zero`:
  unconditional base-case witnesses under standard Lean axioms exhibiting explicit bijective
  Frobenius-equivariant pairings for `∅ ⟶ Spec k` (all `d`) and `Spec k ⟶ Spec k` (`d = 0`).
* `not_exists_bijective_equivariant_pairing_of_zero_eigenvalue`:
  unconditional standard-Lean-axioms sharpness check showing that a nondegenerate `c`-equivariant
  pairing (`c ≠ 0`) forces Frobenius invertibility.

Corresponds 1-to-1:

* module overview.
*
  `grothendieck_lefschetz_poincare_duality`.
*
  `grothendieck_lefschetz_poincare_duality_base_case_empty`,
  `grothendieck_lefschetz_poincare_duality_base_case_spec_field_zero`,
  `not_exists_bijective_equivariant_pairing_of_zero_eigenvalue`.

## References

* Michael Artin, Alexander Grothendieck, and Jean-Louis Verdier, *Théorie des Topos et Cohomologie
  Étale des Schémas* (SGA 4), Tome 3, Lecture Notes in Mathematics 305, Springer-Verlag, Berlin,
  1973, Exposé X, Corollaire 4.3; Exposé XIV, Corollaire 3.2; and Exposé XVIII, Théorème 3.2.5,
  DOI `10.1007/bfb0070714`, MR `0354654`, zbMATH `0245.00002`.
* Alexander Grothendieck, *Cohomologie $\ell$-adique et fonctions $L$* (SGA 5), Lecture Notes in
  Mathematics 589, Springer-Verlag, Berlin, 1977, Exposés III & XII, ISBN `978-3-540-08248-4`.
* Pierre Deligne, *Cohomologie étale* (SGA $4\frac{1}{2}$), Lecture Notes in Mathematics 569,
  Springer-Verlag, Berlin, 1977, Rapport, Théorème 3.2 and [Th. finitude], Théorème 1.1,
  DOI `10.1007/bfb0091516`.
* Reinhardt Kiehl and Rainer Weissauer, *Weil Conjectures, Perverse Sheaves and $\ell$-adic
  Fourier Transform*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 42, Springer-Verlag,
  Berlin, 2001, Chapter II, DOI `10.1007/978-3-662-04576-3`.
* Bhargav Bhatt and Peter Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  99–201, ISBN `978-2-85629-805-3`.
* Antoine Chambert-Loir, *Les conjectures de Weil : origines, approches, g\'en\'eralisations*,
  arXiv:2211.14254 (2022) (source licensed under CC BY 4.0).

## Tags

Grothendieck-Lefschetz trace formula, Poincare duality, ell-adic cohomology, Frobenius equivariance
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

/-! ### 1. Equivariant Poincaré Duality & Trace Formula (`@[megatheorem_corollary]`) -/

private lemma linearEquiv_conj_pow {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) {F : Module.End K V} {G : Module.End K W}
    (he : e.toLinearMap.comp F = G.comp e.toLinearMap) :
    ∀ m : ℕ, e.conj (F ^ m) = G ^ m := by
  intro m
  induction m with
  | zero =>
    ext w
    simp [LinearEquiv.conj_apply, Module.End.one_eq_id]
  | succ m ih =>
    ext w
    have hstep : e (F (e.symm w)) = G w := by
      have := congrArg (fun f ↦ f (e.symm w)) he
      simpa using this
    calc
      e.conj (F ^ (m + 1)) w = e ((F ^ m) (F (e.symm w))) := by
        simp [LinearEquiv.conj_apply, pow_succ]
      _ = e ((F ^ m) (e.symm (e (F (e.symm w))))) := by rw [e.symm_apply_apply]
      _ = e.conj (F ^ m) (G w) := by rw [hstep]; rfl
      _ = (G ^ m) (G w) := by rw [ih]
      _ = (G ^ (m + 1)) w := by simp [pow_succ]

private def pi_equiv_single_of_subsingleton_ne {K : Type*} [Field K]
    {m : ℕ} (V : Fin m → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (i₀ : Fin m) (hsub : ∀ i, i ≠ i₀ → Subsingleton (V i)) :
    (∀ i, V i) ≃ₗ[K] V i₀ :=
  { toFun := fun f ↦ f i₀
    invFun := fun v i ↦ if h : i = i₀ then h ▸ v else 0
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun f ↦ by
      ext i
      by_cases h : i = i₀
      · subst h; simp
      · have := hsub i h
        exact Subsingleton.elim _ _
    right_inv := fun v ↦ by simp }

/-- **Grothendieck–Lefschetz Trace Formula and Frobenius-Equivariant Poincaré Duality on
$\ell$-adic Cohomology** (deduced from
`PaperLib.AlgebraicGeometry.PerverseSheaves.deligne_weil_ii_compact_support_cohomology`):
for any finite field `k`, smooth proper morphism `a : X ⟶ Spec (.of k)` of pure relative
dimension `d`, and prime `ℓ` invertible in `k`:
1. $H^n(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell)$ is finite-dimensional for all $n \in \mathbb{N}$;
2. $H^n(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell) = 0$ for all $n > 2 d$;
3. For every $0 \le i \le 2 d$, there is a bijective $\overline{\mathbb{Q}}_\ell$-bilinear pairing
   $B \colon H^i(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell) \to
   H^{2 d - i}(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell)^*$
   satisfying $B(F_{a, \ell, i}^* x, F_{a, \ell, 2 d - i}^* y) = |k|^d B(x, y)$;
4. For every $m \ge 1$,
   $N_m(X / k) = \sum_{i = 0}^{2 d} (-1)^i \mathrm{Tr}((\mathrm{Frob}_{X/k}^*)^m \mid
   H^i(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell))$. -/
@[megatheorem_corollary]
theorem grothendieck_lefschetz_poincare_duality
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    (∀ n : ℕ, FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n)) ∧
    (∀ n : ℕ, 2 * d < n →
      Subsingleton ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n)) ∧
    (∀ i : Fin (2 * d + 1),
      ∃ B : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.val →ₗ[AlgebraicClosure ℚ_[ℓ]]
          (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ (2 * d - i.val) →ₗ[
            AlgebraicClosure ℚ_[ℓ]]
          AlgebraicClosure ℚ_[ℓ],
        Function.Bijective B ∧
        ∀ x y,
          B (geometricFrobeniusEnd a ℓ i.val x)
            (geometricFrobeniusEnd a ℓ (2 * d - i.val) y) =
          (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ d * B x y) ∧
    (∀ m : ℕ, 1 ≤ m →
      (a.extensionPointCount m : AlgebraicClosure ℚ_[ℓ]) =
        ∑ i : Fin (2 * d + 1),
          (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.val *
            LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _
              ((geometricFrobeniusEnd a ℓ i.val) ^ m)) := by
  let K := AlgebraicClosure ℚ_[ℓ]
  obtain ⟨Hc, _, _, hfinHc, Fc, N, ⟨hN_van, htrace⟩, _, hprop, hsm⟩ :=
    deligne_weil_ii_compact_support_cohomology a ℓ hℓ
  obtain ⟨D, Vc, Wc, _, _, hfinV, _, _, hfinW, FV, FW, hdecomp, hdim_van, hpair, hrel⟩ :=
    hsm (SmoothOfRelativeDimension.smooth (n := d) (f := a))
  have hfin_H (n : ℕ) : FiniteDimensional K
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) := by
    obtain ⟨e, _⟩ := hprop inferInstance n
    have := hfinHc n
    exact e.symm.finiteDimensional
  have htrace_eq (n m : ℕ) :
      LinearMap.trace K (Hc n) ((Fc n) ^ m) =
        LinearMap.trace K ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n)
          ((geometricFrobeniusEnd a ℓ n) ^ m) := by
    obtain ⟨e, he⟩ := hprop inferInstance n
    rw [← linearEquiv_conj_pow e he m, LinearMap.trace_conj']
  by_cases hd : d ≤ D
  · let d₀ : Fin (D + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
    have hV_sub (n : ℕ) (d' : Fin (D + 1)) (hne : d' ≠ d₀) : Subsingleton (Vc d' n) :=
      (hrel d inferInstance d' n (fun h ↦ hne (Fin.ext h))).1
    have hW_sub (n : ℕ) (d' : Fin (D + 1)) (hne : d' ≠ d₀) : Subsingleton (Wc d' n) :=
      (hrel d inferInstance d' n (fun h ↦ hne (Fin.ext h))).2
    have hφ (n : ℕ) :
        ∃ φ : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[K] Vc d₀ n,
          ∀ x, φ (geometricFrobeniusEnd a ℓ n x) = FV d₀ n (φ x) := by
      obtain ⟨⟨eV, heV⟩, _⟩ := hdecomp n
      exact ⟨eV.trans (pi_equiv_single_of_subsingleton_ne (fun d' ↦ Vc d' n) d₀ (hV_sub n)),
        fun x ↦ by simpa [pi_equiv_single_of_subsingleton_ne] using heV x d₀⟩
    have hψ (n : ℕ) :
        ∃ ψ : Hc n ≃ₗ[K] Wc d₀ n, ∀ x, ψ (Fc n x) = FW d₀ n (ψ x) := by
      obtain ⟨_, ⟨eW, heW⟩⟩ := hdecomp n
      exact ⟨eW.trans (pi_equiv_single_of_subsingleton_ne (fun d' ↦ Wc d' n) d₀ (hW_sub n)),
        fun x ↦ by simpa [pi_equiv_single_of_subsingleton_ne] using heW x d₀⟩
    have hH_van (n : ℕ) (hn : 2 * d < n) :
        Subsingleton ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) := by
      obtain ⟨φ, _⟩ := hφ n
      have := (hdim_van d₀ n hn).1
      exact φ.symm.surjective.subsingleton
    have hHc_van (n : ℕ) (hn : 2 * d < n) : Subsingleton (Hc n) := by
      obtain ⟨ψ, _⟩ := hψ n
      have := (hdim_van d₀ n hn).2
      exact ψ.symm.surjective.subsingleton
    refine ⟨hfin_H, hH_van, fun i ↦ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨φ, hφ_eq⟩ := hφ i.val
      obtain ⟨eP, heP⟩ := hprop inferInstance (2 * d - i.val)
      obtain ⟨ψ, hψ_eq⟩ := hψ (2 * d - i.val)
      let χ : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ (2 * d - i.val) ≃ₗ[K]
          Wc d₀ (2 * d - i.val) := eP.trans ψ
      have hχ_eq : ∀ y, χ (geometricFrobeniusEnd a ℓ (2 * d - i.val) y) =
          FW d₀ (2 * d - i.val) (χ y) := by
        intro y
        have hePy : eP (geometricFrobeniusEnd a ℓ (2 * d - i.val) y) =
            Fc (2 * d - i.val) (eP y) := congrArg (fun f ↦ f y) heP
        change ψ (eP (geometricFrobeniusEnd a ℓ (2 * d - i.val) y)) =
            FW d₀ (2 * d - i.val) (ψ (eP y))
        rw [hePy, hψ_eq]
      obtain ⟨B₀, hB₀_bij, hB₀_eq⟩ := hpair d₀ i
      let B : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.val →ₗ[K]
          (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ (2 * d - i.val) →ₗ[K] K :=
        { toFun := fun x ↦ (B₀ (φ x)).comp χ.toLinearMap
          map_add' := fun x₁ x₂ ↦ by ext y; simp
          map_smul' := fun r x ↦ by ext y; simp }
      refine ⟨B, ⟨fun x₁ x₂ h ↦ ?_, fun f ↦ ?_⟩, fun x y ↦ ?_⟩
      · apply φ.injective
        apply hB₀_bij.1
        ext w
        have := congrArg (fun g ↦ g (χ.symm w)) h
        simpa [B] using this
      · obtain ⟨v, hv⟩ := hB₀_bij.2 (f.comp χ.symm.toLinearMap)
        refine ⟨φ.symm v, ?_⟩
        ext y
        have := congrArg (fun g ↦ g (χ y)) hv
        simpa [B] using this
      · simp only [B, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, hφ_eq, hχ_eq]
        exact hB₀_eq (φ x) (χ y)
    · rw [htrace m hm]
      let fHc : ℕ → K := fun i ↦ (-1 : K) ^ i * LinearMap.trace K (Hc i) ((Fc i) ^ m)
      let fH : ℕ → K := fun i ↦
        (-1 : K) ^ i * LinearMap.trace K ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i)
          ((geometricFrobeniusEnd a ℓ i) ^ m)
      have hLHS :
          (∑ i : Fin (N + 1), fHc i.val) =
          ∑ i ∈ Finset.range (max (N + 1) (2 * d + 1)), fHc i := by
        rw [Fin.sum_univ_eq_sum_range fHc]
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi ↦ ?_
        have hgt : N < i := by simp only [Finset.mem_range] at hi; omega
        have := hN_van i hgt
        simp only [fHc]
        rw [show (Fc i) ^ m = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _,
          map_zero, mul_zero]
      have hRHS :
          (∑ i : Fin (2 * d + 1), fH i.val) =
          ∑ i ∈ Finset.range (max (N + 1) (2 * d + 1)), fHc i := by
        rw [Fin.sum_univ_eq_sum_range fH]
        have hcong : ∑ i ∈ Finset.range (2 * d + 1), fH i =
            ∑ i ∈ Finset.range (2 * d + 1), fHc i :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [fH, fHc, htrace_eq]
        rw [hcong]
        refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi ↦ ?_
        have hgt : 2 * d < i := by simp only [Finset.mem_range] at hi; omega
        have := hHc_van i hgt
        simp only [fHc]
        rw [show (Fc i) ^ m = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _,
          map_zero, mul_zero]
      exact hLHS.trans hRHS.symm
  · have hH_sub (n : ℕ) :
        Subsingleton ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) := by
      obtain ⟨⟨eV, _⟩, _⟩ := hdecomp n
      have hpi : Subsingleton (∀ d' : Fin (D + 1), Vc d' n) := by
        have := fun d' : Fin (D + 1) ↦ (hrel d inferInstance d' n (by omega)).1
        exact Pi.instSubsingleton
      exact eV.symm.surjective.subsingleton
    have hHc_sub (n : ℕ) : Subsingleton (Hc n) := by
      obtain ⟨_, ⟨eW, _⟩⟩ := hdecomp n
      have hpi : Subsingleton (∀ d' : Fin (D + 1), Wc d' n) := by
        have := fun d' : Fin (D + 1) ↦ (hrel d inferInstance d' n (by omega)).2
        exact Pi.instSubsingleton
      exact eW.symm.surjective.subsingleton
    refine ⟨hfin_H, fun n _ ↦ hH_sub n, fun i ↦ ?_, fun m hm ↦ ?_⟩
    · have := hH_sub i.val
      have := hH_sub (2 * d - i.val)
      refine ⟨0, ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun f ↦ ⟨0, ?_⟩⟩, fun _ _ ↦ by simp⟩
      ext y
      simp [Subsingleton.elim y 0]
    · rw [htrace m hm]
      have h0L :
          ∑ i : Fin (N + 1), (-1 : K) ^ i.val * LinearMap.trace K (Hc i.val) ((Fc i.val) ^ m) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have := hHc_sub i.val
          rw [show (Fc i.val) ^ m = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _,
            map_zero, mul_zero]
      have h0R :
          ∑ i : Fin (2 * d + 1),
            (-1 : K) ^ i.val * LinearMap.trace K _ ((geometricFrobeniusEnd a ℓ i.val) ^ m) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have := hH_sub i.val
          rw [show (geometricFrobeniusEnd a ℓ i.val) ^ m = 0 from
            LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero, mul_zero]
      rw [h0L, h0R]

/-! ### 2. Unconditional Base Cases and Hypothesis Sharpness (Standard Lean Axioms) -/

/-- Unconditional base case 1 (`emptyToSpec k`, all `d`, under standard Lean axioms): satisfies all
four clauses of `grothendieck_lefschetz_poincare_duality` with the zero pairing `B = 0`. -/
theorem grothendieck_lefschetz_poincare_duality_base_case_empty
    (k : Type u) [Field k] [Finite k] (d ℓ : ℕ) [Fact ℓ.Prime] :
    (∀ n : ℕ, FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n)) ∧
    (∀ n : ℕ, 2 * d < n →
      Subsingleton ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n)) ∧
    (∀ i : Fin (2 * d + 1),
      ∃ B : (geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ i.val →ₗ[
            AlgebraicClosure ℚ_[ℓ]]
          (geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ (2 * d - i.val) →ₗ[
            AlgebraicClosure ℚ_[ℓ]]
          AlgebraicClosure ℚ_[ℓ],
        Function.Bijective B ∧
        ∀ x y,
          B (geometricFrobeniusEnd (emptyToSpec k) ℓ i.val x)
            (geometricFrobeniusEnd (emptyToSpec k) ℓ (2 * d - i.val) y) =
          (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ d * B x y) ∧
    (∀ m : ℕ, 1 ≤ m →
      ((emptyToSpec k).extensionPointCount m : AlgebraicClosure ℚ_[ℓ]) =
        ∑ i : Fin (2 * d + 1),
          (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.val *
            LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _
              ((geometricFrobeniusEnd (emptyToSpec k) ℓ i.val) ^ m)) := by
  have hempty_punit : IsEmpty (Spec (.of PUnit.{u + 1})) :=
    ⟨fun x ↦ x.asIdeal.ne_top_iff_one.mp x.isPrime.ne_top
      (Subsingleton.elim (1 : PUnit.{u + 1}) 0 ▸ x.asIdeal.zero_mem)⟩
  have : IsEmpty (geometricBaseChange (emptyToSpec k)) :=
    ⟨fun x ↦ hempty_punit.false ((pullback.fst (emptyToSpec k) _) x)⟩
  have hsub (n : ℕ) :
      Subsingleton ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n) :=
    Scheme.instSubsingletonEllAdicCohomologyAlgClosedOfIsEmpty _ _ _
  refine ⟨fun n ↦ by have := hsub n; exact ⟨⟨∅, by ext v; simp [Subsingleton.elim v 0]⟩⟩,
    fun n _ ↦ hsub n, fun i ↦ ?_, fun m hm ↦ ?_⟩
  · have := hsub i.val
    have := hsub (2 * d - i.val)
    refine ⟨0, ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun f ↦ ⟨0, ?_⟩⟩, fun x y ↦ by simp⟩
    ext y
    simp [Subsingleton.elim y 0]
  · rw [show (emptyToSpec k).extensionPointCount m = 0 from by
        let : CharP k (ringChar k) := ringChar.charP k
        let : NeZero m := ⟨by omega⟩
        rw [(emptyToSpec k).extensionPointCount_of_neZero m, ← Scheme.Hom.natCard_rationalPoint]
        have : IsEmpty ((emptyToSpec k).RationalPoint
            (ULift.{u} (FiniteField.Extension k (ringChar k) m))) :=
          ⟨fun p ↦ hempty_punit.false (p.val (IsLocalRing.closedPoint _))⟩
        exact Nat.card_of_isEmpty, Nat.cast_zero]
    exact (Finset.sum_eq_zero fun i _ ↦ by
      have := hsub i.val
      rw [show (geometricFrobeniusEnd (emptyToSpec k) ℓ i.val) ^ m = 0 from
        LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero, mul_zero]).symm

/-- Unconditional base case 2 (`Spec k`, `d = 0`, under standard Lean axioms): exhibits an explicit
bijective Frobenius-equivariant Poincaré pairing on `H^0((Spec k)_{k̄}, Q̄_ℓ)` alongside the `d = 0`
trace formula. -/
theorem grothendieck_lefschetz_poincare_duality_base_case_spec_field_zero
    (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] :
    FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0) ∧
    (∀ i : Fin (2 * 0 + 1),
      ∃ B : (geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ i.val →ₗ[
            AlgebraicClosure ℚ_[ℓ]]
          (geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ (2 * 0 - i.val) →ₗ[
            AlgebraicClosure ℚ_[ℓ]]
          AlgebraicClosure ℚ_[ℓ],
        Function.Bijective B ∧
        ∀ x y,
          B (geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ i.val x)
            (geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ (2 * 0 - i.val) y) =
          (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ 0 * B x y) ∧
    (∀ m : ℕ, 1 ≤ m →
      ((𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)).extensionPointCount m :
          AlgebraicClosure ℚ_[ℓ]) =
        ∑ i : Fin (2 * 0 + 1),
          (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.val *
            LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _
              ((geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ i.val) ^ m)) := by
  let K := AlgebraicClosure ℚ_[ℓ]
  let e : (geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0 ≃ₗ[K] K :=
    (Scheme.ellAdicCohomologyAlgClosedIsoOfIso (geometricBaseChangeSpecFieldIso k) ℓ 0).symm.trans
      (Scheme.ellAdicCohomologyAlgClosedZeroSpecFieldLinearEquiv (AlgebraicClosure k) ℓ)
  have hfin : FiniteDimensional K
      ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0) :=
    e.symm.finiteDimensional
  refine ⟨hfin, fun i ↦ ?_, fun m hm ↦ ?_⟩
  · fin_cases i
    let B : (geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0 →ₗ[K]
        (geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0 →ₗ[K] K :=
      { toFun := fun x ↦ e x • e.toLinearMap
        map_add' := fun x₁ x₂ ↦ by simp [add_smul]
        map_smul' := fun r x ↦ by simp [mul_smul] }
    have hB_bij : Function.Bijective B := by
      refine ⟨fun x₁ x₂ h ↦ e.injective ?_, fun f ↦ ⟨e.symm (f (e.symm 1)), ?_⟩⟩
      · have hv := congrArg (fun g ↦ g (e.symm 1)) h
        simpa [B] using hv
      · ext y
        have hy : y = e y • e.symm 1 := by
          apply e.injective
          simp
        conv_rhs => rw [hy, map_smul]
        simp [B, mul_comm]
    refine ⟨B, hB_bij, fun x y ↦ ?_⟩
    simp only [pow_zero, one_mul, geometricFrobeniusEnd_def,
      geometricFrobenius_spec_field, Scheme.Hom.ellAdicCohomologyAlgClosedPullback_id,
      LinearMap.id_apply]
  · rw [Scheme.Hom.extensionPointCount_id (by omega), Nat.cast_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul]
    rw [geometricFrobeniusEnd_def, geometricFrobenius_spec_field,
      Scheme.Hom.ellAdicCohomologyAlgClosedPullback_id, Module.End.one_eq_id.symm, one_pow,
      Module.End.one_eq_id, LinearMap.trace_id, finrank_ellAdicCohomologyAlgClosed_zero_spec_field,
      Nat.cast_one]

/-- Unconditional hypothesis-sharpness check (under standard Lean axioms): over any field `K` and
nonzero scalar `c`, if an endomorphism `F : Module.End K V` has a nonzero kernel vector, then no
bijective bilinear pairing `B : V →ₗ[K] W →ₗ[K] K` can satisfy `B (F x) (G y) = c * B x y`. -/
theorem not_exists_bijective_equivariant_pairing_of_zero_eigenvalue
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {c : K} (hc : c ≠ 0) {F : Module.End K V} {G : Module.End K W}
    {x : V} (hx : x ≠ 0) (hFx : F x = 0) :
    ¬ ∃ B : V →ₗ[K] W →ₗ[K] K,
      Function.Bijective B ∧ ∀ u v, B (F u) (G v) = c * B u v := by
  rintro ⟨B, hB, hFG⟩
  have hBx : B x = 0 := by
    ext y
    have h0 := hFG x y
    rw [hFx, map_zero, LinearMap.zero_apply] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hc
  exact hx (hB.1 (hBx.trans (map_zero B).symm))

-- Non-degenerate universe-polymorphic joint-hypothesis witness for
-- `grothendieck_lefschetz_poincare_duality` (under standard Lean axioms): the étale double cover
-- `Spec (k × k) ⟶ Spec k` over `k = ULift.{u} (ZMod 2)` at `d = 0`, `ℓ = 3`.
private example :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (X : Scheme.{u}) (d : ℕ)
      (a : X ⟶ Spec (.of k)) (_ : IsProper a) (_ : SmoothOfRelativeDimension d a)
      (ℓ : ℕ) (_ : Fact ℓ.Prime),
      Nonempty X ∧ Nontrivial X ∧ (ℓ : k) ≠ 0 := by
  let k := ULift.{u} (ZMod 2)
  let a : Spec (.of (k × k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))
  have hfin : IsFinite a :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hprop : IsProper a := inferInstance
  have hsm0 : Algebra.SmoothOfRelativeDimension 0 k (k × k) :=
    Algebra.smoothOfRelativeDimension_prod_iff.mpr ⟨inferInstance, inferInstance⟩
  have hsm : SmoothOfRelativeDimension 0 a :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.smoothOfRelativeDimension_iff_locally.mp
        (RingHom.smoothOfRelativeDimension_algebraMap.mpr hsm0))
  have hprime : Fact (3 : ℕ).Prime := ⟨by decide⟩
  have h3ne : ((3 : ℕ) : k) ≠ 0 := fun h ↦ absurd (congrArg ULift.down h) (by decide)
  have hp1 : (RingHom.ker (RingHom.fst k k)).IsPrime := RingHom.ker_isPrime (RingHom.fst k k)
  have hp2 : (RingHom.ker (RingHom.snd k k)).IsPrime := RingHom.ker_isPrime (RingHom.snd k k)
  have hne : (⟨RingHom.ker (RingHom.fst k k), hp1⟩ : PrimeSpectrum (k × k)) ≠
      ⟨RingHom.ker (RingHom.snd k k), hp2⟩ := by
    intro h
    have hmem : ((0 : k), (1 : k)) ∈ RingHom.ker (RingHom.snd k k) := by
      have : RingHom.ker (RingHom.fst k k) = RingHom.ker (RingHom.snd k k) :=
        congrArg PrimeSpectrum.asIdeal h
      rw [← this]
      simp [RingHom.mem_ker]
    simp [RingHom.mem_ker] at hmem
  exact ⟨k, inferInstance, inferInstance, Spec (.of (k × k)), 0, a, hprop, hsm, 3, hprime,
    ⟨⟨RingHom.ker (RingHom.fst k k), hp1⟩⟩, ⟨_, _, hne⟩, h3ne⟩

end PaperLib.AlgebraicGeometry.PerverseSheaves
