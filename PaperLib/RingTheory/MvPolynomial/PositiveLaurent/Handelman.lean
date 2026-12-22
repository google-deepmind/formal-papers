module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.InitialForm
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.MetricSpace.Basic

/-!
# Handelman's Positivity Theorem for Multivariate Laurent Polynomials

This module proves the positive-face form of Handelman's theorem for multivariate Laurent
polynomials `AddMonoidAlgebra ℝ (Fin k →₀ ℤ)`: if a real Laurent polynomial `f` is strictly
positive on `(0, ∞)^k` and every directional initial form `laurentInitialForm v f` (`v ≠ 0`) is
coefficientwise positive, then `u * f` is coefficientwise positive for some positive Laurent
polynomial `u`. We also deduce the tuple version producing a common positive multiplier `u`.

## Main declarations

* `PaperLib.exists_pos_mul_isPosLaurent_of_eval_pos_of_initialForm_pos`:
  Handelman's theorem for a single Laurent polynomial with positive directional initial forms.
* `PaperLib.exists_pos_smul_isPosLaurentTuple_of_eval_pos_of_initialForm_pos`:
  tuple version yielding a common positive scalar multiplier `u` for an `n`-tuple of Laurent
  polynomials.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open BigOperators Matrix

namespace PaperLib

section Handelman

variable {k : ℕ}

private theorem evalLaurent_nonneg_of_isNonnegLaurent {a : Fin k → ℝ} (ha : ∀ j, 0 < a j)
    {g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)} (hg : AddMonoidAlgebra.IsNonnegLaurent g) :
    0 ≤ AddMonoidAlgebra.evalLaurent a g := by
  classical
  rw [AddMonoidAlgebra.evalLaurent_def, Finsupp.sum]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (hg m) ?_
  exact Finset.prod_nonneg fun j _ ↦ zpow_nonneg (ha j).le _

private theorem single_finset_prod {ι : Type*} (s : Finset ι) (m : ι → (Fin k →₀ ℤ))
    (e : ι → ℕ) :
    ∏ i ∈ s, (AddMonoidAlgebra.single (m i) (1 : ℝ)) ^ (e i) =
      AddMonoidAlgebra.single (∑ i ∈ s, (e i : ℤ) • m i) (1 : ℝ) := by
  classical
  have hpow : ∀ (x : Fin k →₀ ℤ) (n : ℕ),
      (AddMonoidAlgebra.single x (1 : ℝ)) ^ n =
        AddMonoidAlgebra.single ((n : ℤ) • x) (1 : ℝ) := by
    intro x n
    induction n with
    | zero =>
      simp [AddMonoidAlgebra.one_def]
    | succ n ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      push_cast
      rw [add_smul, one_smul]
  induction s using Finset.induction_on with
  | empty =>
    simp [AddMonoidAlgebra.one_def]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, hpow,
      AddMonoidAlgebra.single_mul_single, one_mul]

/-- Auxiliary rational-matrix kernel spanning lemma: every real vector in the kernel of a rational
matrix `M` cast to `ℝ` is orthogonal to any real vector `y` orthogonal to the rational kernel. -/
private theorem mem_ker_real_eq_span_rat {ι : Type*} [Fintype ι] {m : ℕ}
    (M : Matrix (Fin m) ι ℚ) (y : ι → ℝ)
    (hy_rat : ∀ z : ι → ℚ, M *ᵥ z = 0 → ∑ i : ι, (z i : ℝ) * y i = 0) :
    ∀ lam : ι → ℝ, M.map (Rat.cast : ℚ → ℝ) *ᵥ lam = 0 → ∑ i : ι, lam i * y i = 0 := by
  classical
  let φ : (ι → ℚ) →ₗ[ℚ] (Fin m → ℚ) := Matrix.mulVecLin M
  let K : Submodule ℚ (ι → ℚ) := LinearMap.ker φ
  obtain ⟨U, hKU⟩ := Submodule.exists_isCompl K
  let bK : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K := Module.finBasis ℚ K
  let bU : Module.Basis (Fin (Module.finrank ℚ U)) ℚ U := Module.finBasis ℚ U
  let eKU : (K × U) ≃ₗ[ℚ] (ι → ℚ) := Submodule.prodEquivOfIsCompl K U hKU
  let bAll : Module.Basis (Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ U)) ℚ (ι → ℚ) :=
    (bK.prod bU).map eKU
  let eStd : (ι → ℚ) ≃ₗ[ℚ] (Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ U) → ℚ) :=
    bAll.equivFun
  let P : Matrix (Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ U)) ι ℚ :=
    LinearMap.toMatrix' eStd.toLinearMap
  let Q : Matrix ι (Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ U)) ℚ :=
    LinearMap.toMatrix' eStd.symm.toLinearMap
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_comp, show eStd.symm.toLinearMap.comp eStd.toLinearMap =
      LinearMap.id from by ext x; simp, LinearMap.toMatrix'_id]
  have hφU_inj : Function.Injective (φ.comp U.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hu0 : (u : ι → ℚ) ∈ K ⊓ U := ⟨LinearMap.mem_ker.mpr hu, u.property⟩
    rw [hKU.inf_eq_bot] at hu0
    exact Subtype.ext hu0
  let R : Submodule ℚ (Fin m → ℚ) := LinearMap.range (φ.comp U.subtype)
  obtain ⟨W, hRW⟩ := Submodule.exists_isCompl R
  let eUR : U ≃ₗ[ℚ] R := LinearEquiv.ofInjective (φ.comp U.subtype) hφU_inj
  let bR : Module.Basis (Fin (Module.finrank ℚ U)) ℚ R := bU.map eUR
  let bW : Module.Basis (Fin (Module.finrank ℚ W)) ℚ W := Module.finBasis ℚ W
  let eRW : (R × W) ≃ₗ[ℚ] (Fin m → ℚ) := Submodule.prodEquivOfIsCompl R W hRW
  let bCod : Module.Basis (Fin (Module.finrank ℚ U) ⊕ Fin (Module.finrank ℚ W)) ℚ (Fin m → ℚ) :=
    (bR.prod bW).map eRW
  let eCod : (Fin m → ℚ) ≃ₗ[ℚ] (Fin (Module.finrank ℚ U) ⊕ Fin (Module.finrank ℚ W) → ℚ) :=
    bCod.equivFun
  let L : Matrix (Fin (Module.finrank ℚ U) ⊕ Fin (Module.finrank ℚ W)) (Fin m) ℚ :=
    LinearMap.toMatrix' eCod.toLinearMap
  have hbAll_inl : ∀ a, bAll (Sum.inl a) = (bK a : ι → ℚ) := fun a ↦ by
    simp [bAll, eKU, Module.Basis.prod_apply]
  have hbAll_inr : ∀ b, bAll (Sum.inr b) = (bU b : ι → ℚ) := fun b ↦ by
    simp [bAll, eKU, Module.Basis.prod_apply]
  have hbCod_inl : ∀ b, bCod (Sum.inl b) = φ (bU b : ι → ℚ) := fun b ↦ by
    simp [bCod, bR, eRW, eUR, Module.Basis.prod_apply]; rfl
  have hQ_mulVec : ∀ v, Q *ᵥ v = eStd.symm v := fun v ↦
    LinearMap.toMatrix'_mulVec eStd.symm.toLinearMap v
  have hL_mulVec : ∀ v, L *ᵥ v = eCod v := fun v ↦
    LinearMap.toMatrix'_mulVec eCod.toLinearMap v
  have hLMQ : ∀ j : Fin (Module.finrank ℚ U),
      ∀ r : Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ U),
        (L * M * Q) (Sum.inl j) r = if r = Sum.inr j then 1 else 0 := by
    intro j r
    have hmul : (L * M * Q) *ᵥ Pi.single r (1 : ℚ) = eCod (φ (bAll r)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ_mulVec]
      have hstd : eStd.symm (Pi.single r (1 : ℚ)) = bAll r := by simp [eStd]
      rw [hstd]
      exact hL_mulVec (φ (bAll r))
    have hcol : (L * M * Q) (Sum.inl j) r = ((L * M * Q) *ᵥ Pi.single r (1 : ℚ)) (Sum.inl j) := by
      rw [Matrix.mulVec_single_one]
      rfl
    rw [hcol, hmul]
    cases r with
    | inl a =>
      have h0 : φ (bAll (Sum.inl a)) = 0 := by
        rw [hbAll_inl]
        exact LinearMap.mem_ker.mp (bK a).property
      simp [h0]
    | inr b =>
      have h1 : φ (bAll (Sum.inr b)) = bCod (Sum.inl b) := by
        rw [hbAll_inr, hbCod_inl]
      rw [h1]
      have hev : eCod (bCod (Sum.inl b)) = Pi.single (Sum.inl b) (1 : ℚ) := by
        ext x
        simp [eCod, bCod.equivFun_self, Pi.single_apply, eq_comm]
      rw [hev, Pi.single_apply]
      simp [eq_comm]
  intro lam hlam
  let Mℝ := M.map (Rat.cast : ℚ → ℝ)
  let Pℝ := P.map (Rat.cast : ℚ → ℝ)
  let Qℝ := Q.map (Rat.cast : ℚ → ℝ)
  let Lℝ := L.map (Rat.cast : ℚ → ℝ)
  have hQPℝ : Qℝ * Pℝ = 1 := by
    have hmul : Qℝ * Pℝ = (Q * P).map (Rat.cast : ℚ → ℝ) := by
      ext i j
      simp [Qℝ, Pℝ, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]
    rw [hmul, hQP]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  let c : Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ U) → ℝ := Pℝ *ᵥ lam
  have hlam_eq : lam = Qℝ *ᵥ c := by
    simp only [c, Matrix.mulVec_mulVec, hQPℝ, Matrix.one_mulVec]
  have hc_inr : ∀ j : Fin (Module.finrank ℚ U), c (Sum.inr j) = 0 := by
    intro j
    have h0 : ((Lℝ * Mℝ * Qℝ) *ᵥ c) (Sum.inl j) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hlam_eq, hlam,
        Matrix.mulVec_zero]
      rfl
    have hmap : Lℝ * Mℝ * Qℝ = (L * M * Q).map (Rat.cast : ℚ → ℝ) := by
      have hLM : Lℝ * Mℝ = (L * M).map (Rat.cast : ℚ → ℝ) := by
        ext i r
        simp [Lℝ, Mℝ, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]
      rw [hLM]
      ext i r
      simp [Qℝ, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]
    rw [hmap, Matrix.mulVec, dotProduct] at h0
    have hsum : ∑ r, ((L * M * Q).map (Rat.cast : ℚ → ℝ)) (Sum.inl j) r * c r =
        c (Sum.inr j) := by
      rw [Finset.sum_eq_single (Sum.inr j)]
      · simp [hLMQ j (Sum.inr j)]
      · intro r _ hr
        simp [hLMQ j r, hr]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    linarith
  have hQ_col : ∀ a : Fin (Module.finrank ℚ K), ∀ i : ι, Q i (Sum.inl a) = (bK a : ι → ℚ) i := by
    intro a i
    have hcol : Q i (Sum.inl a) = (Q *ᵥ Pi.single (Sum.inl a) (1 : ℚ)) i := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [hcol, hQ_mulVec]
    have hstd : eStd.symm (Pi.single (Sum.inl a) (1 : ℚ)) = bAll (Sum.inl a) := by simp [eStd]
    rw [hstd, hbAll_inl]
  calc
    ∑ i : ι, lam i * y i
        = ∑ i : ι, (∑ r, Qℝ i r * c r) * y i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hlam_eq]; rfl
    _ = ∑ r, c r * ∑ i : ι, Qℝ i r * y i := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ a : Fin (Module.finrank ℚ K), c (Sum.inl a) * ∑ i : ι, Qℝ i (Sum.inl a) * y i +
          ∑ j : Fin (Module.finrank ℚ U), c (Sum.inr j) * ∑ i : ι, Qℝ i (Sum.inr j) * y i := by
          rw [Fintype.sum_sum_type]
    _ = 0 := by
          have h1 : ∀ a : Fin (Module.finrank ℚ K), ∑ i : ι, Qℝ i (Sum.inl a) * y i = 0 := by
            intro a
            have hker : M *ᵥ (bK a : ι → ℚ) = 0 := LinearMap.mem_ker.mp (bK a).property
            convert hy_rat (bK a : ι → ℚ) hker using 2 with i
            simp [Qℝ, hQ_col a i]
          simp [h1, hc_inr]

/-- Abstract positive-cone character existence (Riesz extension + Tychonoff + Krein–Milman):
in an ordered `ℝ`-algebra `(B, P)` with order unit `1`, if `b₀ - ε • 1 ∉ P` for every `ε > 0`,
then there exists a positive normalized linear functional `χ : B → ℝ` with `χ b₀ ≤ 0` that is
multiplicative against every element `p ∈ P` with `1 - p ∈ P`. -/
private theorem exists_positive_extremal_le_zero {B : Type*} [CommRing B] [Algebra ℝ B]
    (P : PointedCone ℝ B) (hP_one : (1 : B) ∈ P)
    (hP_mul : ∀ {x y : B}, x ∈ P → y ∈ P → x * y ∈ P)
    (hP_scalar : ∀ c : ℝ, c • (1 : B) ∈ P → 0 ≤ c)
    (h1ne : (1 : B) ≠ 0)
    (hbound : ∀ x : B, ∃ C : ℝ, 0 ≤ C ∧ C • (1 : B) - x ∈ P ∧ C • (1 : B) + x ∈ P)
    (b₀ : B) (hnoε : ∀ ε : ℝ, 0 < ε → b₀ - ε • (1 : B) ∉ P) :
    ∃ χ : B → ℝ,
      (∀ x y : B, χ (x + y) = χ x + χ y) ∧
      (∀ (c : ℝ) (x : B), χ (c • x) = c * χ x) ∧
      (∀ x ∈ P, 0 ≤ χ x) ∧
      χ 1 = 1 ∧
      χ b₀ ≤ 0 ∧
      (∀ p : B, p ∈ P → (1 : B) - p ∈ P → ∀ x : B, χ (p * x) = χ p * χ x) := by
  classical
  have hP_add : ∀ {x y : B}, x ∈ P → y ∈ P → x + y ∈ P := fun hx hy ↦ P.add_mem hx hy
  have hP_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ {x : B}, x ∈ P → c • x ∈ P := by
    intro c hc x hx
    exact P.smul_mem hc hx
  -- Step 1: Produce a positive normalized linear functional `g₀ : B →ₗ[ℝ] ℝ` with `g₀ b₀ ≤ 0`.
  have hex_lin : ∃ g₀ : B →ₗ[ℝ] ℝ, g₀ 1 = 1 ∧ g₀ b₀ ≤ 0 ∧ ∀ x ∈ P, 0 ≤ g₀ x := by
    by_cases hdep : ∃ c : ℝ, b₀ = c • (1 : B)
    · rcases hdep with ⟨c, hb₀⟩
      have hc0 : c ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hmem : b₀ - (c / 2) • (1 : B) ∈ P := by
          rw [hb₀, show c • (1 : B) - (c / 2) • (1 : B) = (c / 2) • (1 : B) by
            rw [← sub_smul]; congr 1; ring]
          exact hP_smul (by linarith) hP_one
        exact hnoε (c / 2) (by linarith) hmem
      let dom : Submodule ℝ B := Submodule.span ℝ {(1 : B)}
      let coeff1 : dom → ℝ := fun x ↦ Classical.choose (Submodule.mem_span_singleton.mp x.property)
      have hcoeff1_spec : ∀ x : dom, coeff1 x • (1 : B) = x.val := fun x ↦
        Classical.choose_spec (Submodule.mem_span_singleton.mp x.property)
      have hcoeff1_uniq : ∀ (x : dom) (t : ℝ), t • (1 : B) = x.val → coeff1 x = t := by
        intro x t ht
        have hcomb : (coeff1 x - t) • (1 : B) = 0 := by
          rw [sub_smul, hcoeff1_spec x, ht, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hcomb).resolve_right h1ne)
      let f0 : B →ₗ.[ℝ] ℝ :=
        { domain := dom
          toFun :=
            { toFun := coeff1
              map_add' := fun x y ↦ hcoeff1_uniq (x + y) (coeff1 x + coeff1 y) (by
                rw [add_smul, hcoeff1_spec x, hcoeff1_spec y]; rfl)
              map_smul' := fun r x ↦ by
                simp only [RingHom.id_apply, smul_eq_mul]
                exact hcoeff1_uniq (r • x) (r * coeff1 x) (by
                  rw [mul_smul, hcoeff1_spec x]; rfl) } }
      obtain ⟨g, hgeq, hgpos⟩ := riesz_extension P f0
        (fun x hx ↦ hP_scalar (coeff1 x) ((hcoeff1_spec x).symm ▸ hx))
        (fun y ↦ by
          obtain ⟨C, _, _, hCadd⟩ := hbound y
          exact ⟨⟨C • 1, Submodule.mem_span_singleton.mpr ⟨C, rfl⟩⟩, hCadd⟩)
      have hg1 : g 1 = 1 := by
        have h1m : (1 : B) ∈ dom := Submodule.subset_span rfl
        rw [hgeq ⟨1, h1m⟩]
        exact hcoeff1_uniq ⟨1, h1m⟩ 1 (one_smul _ _)
      refine ⟨g, hg1, ?_, hgpos⟩
      rw [hb₀, map_smul, hg1, smul_eq_mul, mul_one]
      exact hc0
    · push Not at hdep
      let T : Set ℝ := { t : ℝ | b₀ - t • (1 : B) ∈ P }
      obtain ⟨C₀, _, _, hC₀add⟩ := hbound b₀
      have hT_ne : T.Nonempty := ⟨-C₀, by
        change b₀ - (-C₀) • (1 : B) ∈ P
        simpa [neg_smul, sub_neg_eq_add, add_comm] using hC₀add⟩
      have hT_bdd : BddAbove T := ⟨0, fun t ht ↦ by
        by_contra hpos; push Not at hpos; exact hnoε t hpos ht⟩
      let lam : ℝ := sSup T
      have hlam_le : lam ≤ 0 := csSup_le hT_ne fun t ht ↦ by
        by_contra hpos; push Not at hpos; exact hnoε t hpos ht
      have hlin : ∀ α β : ℝ, α • (1 : B) + β • b₀ = 0 → α = 0 ∧ β = 0 := by
        intro α β h0
        by_cases hβ : β = 0
        · subst hβ
          simp only [zero_smul, add_zero] at h0
          exact ⟨(smul_eq_zero.mp h0).resolve_right h1ne, rfl⟩
        · exfalso
          have hb : b₀ = (-α / β) • (1 : B) := by
            have h1 : β • b₀ = (-α) • (1 : B) := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
            have h2 := congrArg (β⁻¹ • ·) h1
            simp only [inv_smul_smul₀ hβ, smul_smul] at h2
            rw [h2]; congr 1; ring
          exact hdep (-α / β) hb
      let dom : Submodule ℝ B := Submodule.span ℝ {(1 : B), b₀}
      have hdom_mem : ∀ x ∈ dom, ∃ α β : ℝ, α • (1 : B) + β • b₀ = x := fun x hx ↦
        Submodule.mem_span_pair.mp hx
      let coeffPair : dom → ℝ × ℝ := fun x ↦
        (Classical.choose (hdom_mem x.val x.property),
         Classical.choose (Classical.choose_spec (hdom_mem x.val x.property)))
      have hcoeff_spec : ∀ x : dom,
          (coeffPair x).1 • (1 : B) + (coeffPair x).2 • b₀ = x.val := fun x ↦
        Classical.choose_spec (Classical.choose_spec (hdom_mem x.val x.property))
      have hcoeff_uniq : ∀ (x : dom) (α β : ℝ), α • (1 : B) + β • b₀ = x.val →
          (coeffPair x).1 = α ∧ (coeffPair x).2 = β := by
        intro x α β hab
        have hdiff : ((coeffPair x).1 - α) • (1 : B) + ((coeffPair x).2 - β) • b₀ = 0 := by
          rw [sub_smul, sub_smul]
          have hs := hcoeff_spec x
          rw [← hab] at hs
          calc
            (coeffPair x).1 • (1 : B) - α • (1 : B) + ((coeffPair x).2 • b₀ - β • b₀)
                = ((coeffPair x).1 • (1 : B) + (coeffPair x).2 • b₀) -
                    (α • (1 : B) + β • b₀) := by abel
            _ = 0 := sub_eq_zero.mpr hs
        have ⟨h1, h2⟩ := hlin _ _ hdiff
        exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
      let f0 : B →ₗ.[ℝ] ℝ :=
        { domain := dom
          toFun :=
            { toFun := fun x ↦ (coeffPair x).1 + (coeffPair x).2 * lam
              map_add' := fun x y ↦ by
                have hadd : ((coeffPair x).1 + (coeffPair y).1) • (1 : B) +
                    ((coeffPair x).2 + (coeffPair y).2) • b₀ = (x + y).val := by
                  rw [add_smul, add_smul]
                  calc
                    _ = ((coeffPair x).1 • (1 : B) + (coeffPair x).2 • b₀) +
                          ((coeffPair y).1 • (1 : B) + (coeffPair y).2 • b₀) := by abel
                    _ = x.val + y.val := by rw [hcoeff_spec x, hcoeff_spec y]
                obtain ⟨h1, h2⟩ := hcoeff_uniq (x + y) _ _ hadd
                rw [h1, h2]; ring
              map_smul' := fun r x ↦ by
                have hsm : (r * (coeffPair x).1) • (1 : B) +
                    (r * (coeffPair x).2) • b₀ = (r • x).val := by
                  rw [mul_smul, mul_smul, ← smul_add, hcoeff_spec x]; rfl
                obtain ⟨h1, h2⟩ := hcoeff_uniq (r • x) _ _ hsm
                simp only [RingHom.id_apply, smul_eq_mul]
                rw [h1, h2]; ring } }
      have hf0_nonneg : ∀ x : dom, (x : B) ∈ P → 0 ≤ f0 x := by
        intro x hx
        change 0 ≤ (coeffPair x).1 + (coeffPair x).2 * lam
        set α := (coeffPair x).1
        set β := (coeffPair x).2
        have hx' : α • (1 : B) + β • b₀ ∈ P := (hcoeff_spec x).symm ▸ hx
        rcases lt_trichotomy β 0 with hβlt | hβ0 | hβgt
        · have hub : ∀ t ∈ T, t ≤ -α / β := by
            intro t ht
            have hcomb : (α + β * t) • (1 : B) ∈ P := by
              have h1 := hP_add (hP_smul (by linarith : 0 ≤ -β) ht) hx'
              convert h1 using 1
              rw [smul_sub, neg_smul, neg_smul, smul_smul, add_smul]
              abel
            have hnn := hP_scalar (α + β * t) hcomb
            rw [le_div_iff_of_neg hβlt]
            linarith
          have hle : lam ≤ -α / β := csSup_le hT_ne hub
          rw [le_div_iff_of_neg hβlt] at hle
          linarith
        · rw [hβ0] at hx' ⊢
          simp only [zero_smul, add_zero, zero_mul] at hx' ⊢
          exact hP_scalar α hx'
        · have hmemT : -α / β ∈ T := by
            change b₀ - (-α / β) • (1 : B) ∈ P
            have h1 := hP_smul (inv_nonneg.mpr hβgt.le) hx'
            convert h1 using 1
            rw [smul_add, inv_smul_smul₀ hβgt.ne', smul_smul, neg_div, neg_smul, sub_neg_eq_add,
              add_comm]
            congr 2
            ring
          have hle : -α / β ≤ lam := le_csSup hT_bdd hmemT
          rw [div_le_iff₀ hβgt] at hle
          linarith
      obtain ⟨g, hgeq, hgpos⟩ := riesz_extension P f0 hf0_nonneg fun y ↦ by
        obtain ⟨C, _, _, hCadd⟩ := hbound y
        exact ⟨⟨C • 1, Submodule.mem_span_pair.mpr ⟨C, 0, by simp⟩⟩, hCadd⟩
      have hg1 : g 1 = 1 := by
        have h1m : (1 : B) ∈ dom := Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩
        rw [hgeq ⟨1, h1m⟩]
        obtain ⟨h1, h2⟩ := hcoeff_uniq ⟨1, h1m⟩ 1 0 (by simp)
        change (coeffPair ⟨1, h1m⟩).1 + (coeffPair ⟨1, h1m⟩).2 * lam = 1
        rw [h1, h2]; ring
      have hgb₀ : g b₀ = lam := by
        have hbm : b₀ ∈ dom := Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩
        rw [hgeq ⟨b₀, hbm⟩]
        obtain ⟨h1, h2⟩ := hcoeff_uniq ⟨b₀, hbm⟩ 0 1 (by simp)
        change (coeffPair ⟨b₀, hbm⟩).1 + (coeffPair ⟨b₀, hbm⟩).2 * lam = lam
        rw [h1, h2]; ring
      exact ⟨g, hg1, hgb₀ ▸ hlam_le, hgpos⟩
  -- Step 2: Compact state space `K ⊆ (B → ℝ)` and Krein–Milman extreme minimizer `χ`.
  let K : Set (B → ℝ) :=
    { φ : B → ℝ |
      (∀ x y : B, φ (x + y) = φ x + φ y) ∧
      (∀ (c : ℝ) (x : B), φ (c • x) = c * φ x) ∧
      (∀ x ∈ P, 0 ≤ φ x) ∧
      φ 1 = 1 }
  obtain ⟨g₀, hg₀1, hg₀b₀, hg₀P⟩ := hex_lin
  have hK_ne : K.Nonempty :=
    ⟨g₀, fun x y ↦ map_add g₀ x y, fun c x ↦ map_smul g₀ c x, hg₀P, hg₀1⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { φ : B → ℝ | ∀ x y : B, φ (x + y) = φ x + φ y } := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
      exact isClosed_eq (continuous_apply (x + y))
        ((continuous_apply x).add (continuous_apply y))
    have h2 : IsClosed { φ : B → ℝ | ∀ (c : ℝ) (x : B), φ (c • x) = c * φ x } := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun c ↦ isClosed_iInter fun x ↦ ?_
      exact isClosed_eq (continuous_apply (c • x))
        (continuous_const.mul (continuous_apply x))
    have h3 : IsClosed { φ : B → ℝ | ∀ x ∈ P, 0 ≤ φ x } := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_le continuous_const (continuous_apply x)
    have h4 : IsClosed { φ : B → ℝ | φ 1 = 1 } :=
      isClosed_eq (continuous_apply (1 : B)) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  let bound : B → ℝ := fun x ↦ Classical.choose (hbound x)
  have hbound_spec : ∀ x : B, 0 ≤ bound x ∧
      bound x • (1 : B) - x ∈ P ∧ bound x • (1 : B) + x ∈ P :=
    fun x ↦ Classical.choose_spec (hbound x)
  have hK_sub : K ⊆ Set.univ.pi fun x : B ↦ Set.Icc (-bound x) (bound x) := by
    rintro φ ⟨hadd, hsmul, hPφ, h1⟩ x _
    have hneg : ∀ y : B, φ (-y) = -φ y := fun y ↦ by simpa using hsmul (-1) y
    have hsub : ∀ y z : B, φ (y - z) = φ y - φ z := fun y z ↦ by
      rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]
    have hle1 : 0 ≤ φ (bound x • (1 : B) - x) := hPφ _ (hbound_spec x).2.1
    have hle2 : 0 ≤ φ (bound x • (1 : B) + x) := hPφ _ (hbound_spec x).2.2
    rw [hsub, hsmul, h1, mul_one] at hle1
    rw [hadd, hsmul, h1, mul_one] at hle2
    exact ⟨by linarith, by linarith⟩
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  obtain ⟨φMin, hφMinK, hφMin⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_apply b₀).continuousOn
  let μ : ℝ := φMin b₀
  have hμ_le : μ ≤ 0 := (hφMin ⟨fun x y ↦ map_add g₀ x y,
    fun c x ↦ map_smul g₀ c x, hg₀P, hg₀1⟩).trans hg₀b₀
  let K₀ : Set (B → ℝ) := K ∩ { φ : B → ℝ | φ b₀ = μ }
  have hK₀_ne : K₀.Nonempty := ⟨φMin, hφMinK, rfl⟩
  have hK₀_closed : IsClosed K₀ :=
    hK_closed.inter (isClosed_eq (continuous_apply b₀) continuous_const)
  have hK₀_compact : IsCompact K₀ :=
    hK_compact.of_isClosed_subset hK₀_closed Set.inter_subset_left
  obtain ⟨χ, hχ_ext₀⟩ := hK₀_compact.extremePoints_nonempty hK₀_ne
  have hχK : χ ∈ K := hχ_ext₀.1.1
  have hχb₀ : χ b₀ = μ := hχ_ext₀.1.2
  have hχ_ext : χ ∈ K.extremePoints ℝ := by
    refine ⟨hχK, fun φ₁ hφ₁ φ₂ hφ₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hval := congrFun hcomb b₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hχb₀] at hval
    have h1ge : μ ≤ φ₁ b₀ := hφMin hφ₁
    have h2ge : μ ≤ φ₂ b₀ := hφMin hφ₂
    have h1eq : φ₁ b₀ = μ := by
      have hmul : 0 ≤ b * (φ₂ b₀ - μ) := mul_nonneg hb.le (sub_nonneg.mpr h2ge)
      have hmul1 : 0 ≤ a * (φ₁ b₀ - μ) := mul_nonneg ha.le (sub_nonneg.mpr h1ge)
      have hsum : a * (φ₁ b₀ - μ) + b * (φ₂ b₀ - μ) = 0 := by nlinarith
      nlinarith
    have h2eq : φ₂ b₀ = μ := by
      have hmul : 0 ≤ a * (φ₁ b₀ - μ) := mul_nonneg ha.le (sub_nonneg.mpr h1ge)
      have hmul2 : 0 ≤ b * (φ₂ b₀ - μ) := mul_nonneg hb.le (sub_nonneg.mpr h2ge)
      have hsum : a * (φ₁ b₀ - μ) + b * (φ₂ b₀ - μ) = 0 := by nlinarith
      nlinarith
    exact hχ_ext₀.2 ⟨hφ₁, h1eq⟩ ⟨hφ₂, h2eq⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  -- Step 3: `χ` is multiplicative against every `p ∈ P` with `1 - p ∈ P`.
  have hχ_add : ∀ x y : B, χ (x + y) = χ x + χ y := hχK.1
  have hχ_smul : ∀ (c : ℝ) (x : B), χ (c • x) = c * χ x := hχK.2.1
  have hχ_P : ∀ x ∈ P, 0 ≤ χ x := hχK.2.2.1
  have hχ_one : χ 1 = 1 := hχK.2.2.2
  have hχ_sub : ∀ x y : B, χ (x - y) = χ x - χ y := fun x y ↦ by
    rw [sub_eq_add_neg, hχ_add, show χ (-y) = -χ y by simpa using hχ_smul (-1) y, sub_eq_add_neg]
  refine ⟨χ, hχ_add, hχ_smul, hχ_P, hχ_one, hχb₀ ▸ hμ_le, fun p hp h1p x ↦ ?_⟩
  have hp0 : 0 ≤ χ p := hχ_P p hp
  have hp1 : χ p ≤ 1 := by
    have := hχ_P _ h1p
    rw [hχ_sub, hχ_one] at this
    linarith
  by_cases h0 : χ p = 0
  · rw [h0, zero_mul]
    have hsub := hχ_P (p * (bound x • (1 : B) - x)) (hP_mul hp (hbound_spec x).2.1)
    have hadd := hχ_P (p * (bound x • (1 : B) + x)) (hP_mul hp (hbound_spec x).2.2)
    rw [mul_sub, mul_smul_comm, mul_one, hχ_sub, hχ_smul, h0, mul_zero, zero_sub] at hsub
    rw [mul_add, mul_smul_comm, mul_one, hχ_add, hχ_smul, h0, mul_zero, zero_add] at hadd
    linarith
  · by_cases h1 : χ p = 1
    · have hq0 : χ ((1 : B) - p) = 0 := by rw [hχ_sub, hχ_one, h1, sub_self]
      have hsub := hχ_P (((1 : B) - p) * (bound x • (1 : B) - x))
        (hP_mul h1p (hbound_spec x).2.1)
      have hadd := hχ_P (((1 : B) - p) * (bound x • (1 : B) + x))
        (hP_mul h1p (hbound_spec x).2.2)
      rw [mul_sub, mul_smul_comm, mul_one, hχ_sub, hχ_smul, hq0, mul_zero, zero_sub] at hsub
      rw [mul_add, mul_smul_comm, mul_one, hχ_add, hχ_smul, hq0, mul_zero, zero_add] at hadd
      have hqx : χ (((1 : B) - p) * x) = 0 := by linarith
      rw [sub_mul, one_mul, hχ_sub] at hqx
      rw [h1, one_mul]
      linarith
    · have hpos : 0 < χ p := lt_of_le_of_ne hp0 (Ne.symm h0)
      have hpos1 : 0 < 1 - χ p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
      let φ₁ : B → ℝ := fun y ↦ (χ p)⁻¹ * χ (p * y)
      let φ₂ : B → ℝ := fun y ↦ (1 - χ p)⁻¹ * χ (((1 : B) - p) * y)
      have hφ₁K : φ₁ ∈ K := by
        refine ⟨fun y z ↦ ?_, fun c y ↦ ?_, fun y hy ↦ ?_, ?_⟩
        · simp only [φ₁, mul_add, hχ_add]
        · simp only [φ₁, mul_smul_comm, hχ_smul]; ring
        · exact mul_nonneg (inv_nonneg.mpr hpos.le) (hχ_P _ (hP_mul hp hy))
        · simp [φ₁, inv_mul_cancel₀ hpos.ne']
      have hφ₂K : φ₂ ∈ K := by
        refine ⟨fun y z ↦ ?_, fun c y ↦ ?_, fun y hy ↦ ?_, ?_⟩
        · simp only [φ₂, mul_add, hχ_add]
        · simp only [φ₂, mul_smul_comm, hχ_smul]; ring
        · exact mul_nonneg (inv_nonneg.mpr hpos1.le) (hχ_P _ (hP_mul h1p hy))
        · simp [φ₂, hχ_sub, hχ_one, inv_mul_cancel₀ hpos1.ne']
      have hseg : χ ∈ openSegment ℝ φ₁ φ₂ := by
        refine ⟨χ p, 1 - χ p, hpos, hpos1, by ring, ?_⟩
        ext y
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φ₁, φ₂]
        rw [mul_inv_cancel_left₀ hpos.ne', mul_inv_cancel_left₀ hpos1.ne',
          ← hχ_add, ← add_mul, add_sub_cancel, one_mul]
      have hEq : φ₁ = χ := hχ_ext.2 hφ₁K hφ₂K hseg
      have hy := congrFun hEq x
      simp only [φ₁] at hy
      calc
        χ (p * x) = χ p * ((χ p)⁻¹ * χ (p * x)) := (mul_inv_cancel_left₀ hpos.ne' _).symm
        _ = χ p * χ x := by rw [hy]

/-- Split an integer relation `∑ m : S, aZ m * (m j - m₀ j) = 0` into balanced nonnegative integer
exponents `z, w : S → ℕ` with equal degree sum and equal exponent sum. -/
private theorem balanced_nat_split {S : Finset (Fin k →₀ ℤ)} (m₀ : S) (aZ : S → ℤ)
    (haZ : ∀ j : Fin k, ∑ m : S, aZ m * (m.val j - m₀.val j) = 0) :
    ∃ z w : S → ℕ,
      (∀ m : S, z m = (aZ m).toNat + if m = m₀ then ∑ m' : S, (-aZ m').toNat else 0) ∧
      (∀ m : S, w m = (-aZ m).toNat + if m = m₀ then ∑ m' : S, (aZ m').toNat else 0) ∧
      (∑ m : S, z m) = (∑ m : S, w m) ∧
      (∑ m : S, (z m : ℤ) • m.val) = (∑ m : S, (w m : ℤ) • m.val) := by
  classical
  let z0 : S → ℕ := fun m ↦ (aZ m).toNat
  let w0 : S → ℕ := fun m ↦ (-aZ m).toNat
  have haZ_split : ∀ m : S, (z0 m : ℤ) - (w0 m : ℤ) = aZ m := fun m ↦ by
    simp only [z0, w0]; omega
  let Sz : ℕ := ∑ m : S, z0 m
  let Sw : ℕ := ∑ m : S, w0 m
  let z : S → ℕ := fun m ↦ z0 m + if m = m₀ then Sw else 0
  let w : S → ℕ := fun m ↦ w0 m + if m = m₀ then Sz else 0
  refine ⟨z, w, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · simp only [z, w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Sz, Sw, add_comm]
  · ext j
    have hcoeff : ∀ (t : Finset S) (g : S → (Fin k →₀ ℤ)),
        (∑ m ∈ t, g m) j = ∑ m ∈ t, g m j := by
      intro t g
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hcoeff, hcoeff]
    simp only [smul_apply, zsmul_eq_mul]
    have hdiff : ∑ m : S, ((z m : ℤ) - (w m : ℤ)) * m.val j = 0 := by
      have h1 : ∑ m : S, ((z0 m : ℤ) - (w0 m : ℤ)) * m.val j +
          ((Sw : ℤ) - (Sz : ℤ)) * m₀.val j =
          ∑ m : S, aZ m * (m.val j - m₀.val j) := by
        have hSwSz : (Sw : ℤ) - (Sz : ℤ) = -∑ m : S, aZ m := by
          simp only [Sz, Sw, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have := haZ_split m; omega
        rw [hSwSz]
        simp_rw [haZ_split]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      calc
        ∑ m : S, ((z m : ℤ) - (w m : ℤ)) * m.val j
            = ∑ m : S, (((z0 m : ℤ) - (w0 m : ℤ)) * m.val j +
                (if m = m₀ then (Sw : ℤ) - (Sz : ℤ) else 0) * m.val j) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp only [z, w]
              split_ifs <;> push_cast <;> ring
        _ = ∑ m : S, ((z0 m : ℤ) - (w0 m : ℤ)) * m.val j +
              ((Sw : ℤ) - (Sz : ℤ)) * m₀.val j := by
              rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single m₀]
              · simp
              · intro b _ hb; simp [hb]
              · intro hnot; exact (hnot (Finset.mem_univ m₀)).elim
        _ = 0 := h1.trans (haZ j)
    have hsub : ∑ m : S, (z m : ℤ) * m.val j - ∑ m : S, (w m : ℤ) * m.val j = 0 := by
      simpa [sub_mul, Finset.sum_sub_distrib] using hdiff
    exact sub_eq_zero.mp hsub

/-- Contradiction from a multiplicative nonnegative weight vector `α` on `S = f.coeff.support`
satisfying `∑ α = 1` and `∑ f.coeff m * α m ≤ 0` when `f > 0` on `(0, ∞)^k` and every directional
initial form of `f` is positive. -/
private theorem handelman_character_contradiction
    (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
    (hf0 : f ≠ 0)
    (heval : ∀ a : Fin k → ℝ, (∀ j, 0 < a j) → 0 < AddMonoidAlgebra.evalLaurent a f)
    (hinit : ∀ v : Fin k → ℝ, v ≠ 0 →
      AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v f))
    (α : f.coeff.support → ℝ)
    (hα_nn : ∀ m : f.coeff.support, 0 ≤ α m)
    (hα_sum : ∑ m : f.coeff.support, α m = 1)
    (hα_f : ∑ m : f.coeff.support, f.coeff m.val * α m ≤ 0)
    (hα_mult : ∀ (z w : f.coeff.support → ℕ),
      (∑ m : f.coeff.support, z m) = (∑ m : f.coeff.support, w m) →
      (∑ m : f.coeff.support, (z m : ℤ) • m.val) = (∑ m : f.coeff.support, (w m : ℤ) • m.val) →
      ∏ m : f.coeff.support, (α m) ^ (z m) = ∏ m : f.coeff.support, (α m) ^ (w m)) :
    False := by
  classical
  let S := f.coeff.support
  let F : Finset S := Finset.univ.filter fun m : S ↦ 0 < α m
  have hF_ne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∀ m : S, α m = 0 := fun m ↦ by
      have hnot : ¬ (0 < α m) := fun hpos ↦ by
        have : m ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpos⟩
        rw [hempty] at this
        exact Finset.notMem_empty m this
      linarith [hα_nn m]
    have hsum0 : ∑ m : S, α m = 0 := Finset.sum_eq_zero fun m _ ↦ hzero m
    linarith
  obtain ⟨m₀, hm₀F⟩ := hF_ne
  let R : Finset S := Finset.univ \ F
  by_cases hR_ne : R.Nonempty
  · -- Case 1: `R = S \ F` is nonempty. Use Farkas over `ℚ` to find a direction `v` exposing `F`.
    have hex_v : ∀ m₁ ∈ R, ∃ v : Fin k → ℚ,
        (∀ m ∈ F, ∑ j : Fin k, ((m.val j - m₀.val j : ℤ) : ℚ) * v j = 0) ∧
        (∀ m ∈ R, ∑ j : Fin k, ((m.val j - m₀.val j : ℤ) : ℚ) * v j ≤ 0) ∧
        ∑ j : Fin k, ((m₁.val j - m₀.val j : ℤ) : ℚ) * v j < 0 := by
      intro m₁ hm₁R
      by_contra hnov
      push Not at hnov
      let A : Matrix (F ⊕ F ⊕ R) (Fin k) ℚ := fun row j ↦
        match row with
        | Sum.inl m => ((m.val.val j - m₀.val j : ℤ) : ℚ)
        | Sum.inr (Sum.inl m) => -((m.val.val j - m₀.val j : ℤ) : ℚ)
        | Sum.inr (Sum.inr m) => ((m.val.val j - m₀.val j : ℤ) : ℚ)
      let c : Fin k → ℚ := fun j ↦ -((m₁.val j - m₀.val j : ℤ) : ℚ)
      have hfarkas_rhs : ∀ v : Fin k → ℚ, A *ᵥ v ≤ 0 → c ⬝ᵥ v ≤ 0 := by
        intro v hv
        have hF0 : ∀ m ∈ F, ∑ j : Fin k, ((m.val j - m₀.val j : ℤ) : ℚ) * v j = 0 := by
          intro m hm
          have h1 : (A *ᵥ v) (Sum.inl ⟨m, hm⟩) ≤ 0 := hv (Sum.inl ⟨m, hm⟩)
          have h2 : (A *ᵥ v) (Sum.inr (Sum.inl ⟨m, hm⟩)) ≤ 0 :=
            hv (Sum.inr (Sum.inl ⟨m, hm⟩))
          simp only [Matrix.mulVec, dotProduct, A, neg_mul, Finset.sum_neg_distrib] at h1 h2
          linarith
        have hRle : ∀ m ∈ R, ∑ j : Fin k, ((m.val j - m₀.val j : ℤ) : ℚ) * v j ≤ 0 := by
          intro m hm
          have h1 : (A *ᵥ v) (Sum.inr (Sum.inr ⟨m, hm⟩)) ≤ 0 :=
            hv (Sum.inr (Sum.inr ⟨m, hm⟩))
          simpa only [Matrix.mulVec, dotProduct, A] using h1
        have hge := hnov v hF0 hRle
        simp only [dotProduct, c, neg_mul, Finset.sum_neg_distrib]
        linarith
      obtain ⟨y, hy_nn, hy_eq⟩ := (Matrix.farkas_homogeneous A c).mpr hfarkas_rhs
      let D : ℕ := ∏ row : F ⊕ F ⊕ R, (y row).den
      have hD_pos : 0 < D := Finset.prod_pos fun row _ ↦ (y row).pos
      have hD_dvd : ∀ row : F ⊕ F ⊕ R, (y row).den ∣ D :=
        fun row ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ row)
      let yN : (F ⊕ F ⊕ R) → ℕ := fun row ↦
        (y row).num.toNat * (D / (y row).den)
      have hyN_cast : ∀ row, (yN row : ℚ) = (D : ℚ) * y row := by
        intro row
        have hnn : 0 ≤ (y row).num := Rat.num_nonneg.mpr (hy_nn row)
        have hdiv : ((D / (y row).den : ℕ) : ℚ) = (D : ℚ) / ((y row).den : ℚ) :=
          Nat.cast_div (hD_dvd row) (Nat.cast_ne_zero.mpr (y row).pos.ne')
        have hnum : ((y row).num.toNat : ℚ) = ((y row).num : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        calc
          (yN row : ℚ) = ((y row).num : ℚ) * ((D : ℚ) / ((y row).den : ℚ)) := by
            rw [Nat.cast_mul, hnum, hdiv]
          _ = (D : ℚ) * (((y row).num : ℚ) / ((y row).den : ℚ)) := by ring
          _ = (D : ℚ) * y row := by rw [Rat.num_div_den]
      let aZ : S → ℤ := fun m ↦
        if hm : m ∈ F then
          (yN (Sum.inl ⟨m, hm⟩) : ℤ) - (yN (Sum.inr (Sum.inl ⟨m, hm⟩)) : ℤ)
        else
          have hmR : m ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩
          (yN (Sum.inr (Sum.inr ⟨m, hmR⟩)) : ℤ) + if m = m₁ then (D : ℤ) else 0
      have haZ_sum : ∀ j : Fin k, ∑ m : S, aZ m * (m.val j - m₀.val j) = 0 := by
        intro j
        suffices hq : ((∑ m : S, aZ m * (m.val j - m₀.val j) : ℤ) : ℚ) = 0 from
          Int.cast_eq_zero.mp hq
        have hj := congrFun hy_eq j
        have hDj : (D : ℚ) * ((Aᵀ *ᵥ y) j - c j) = 0 := by rw [hj, sub_self, mul_zero]
        have hFsum : ∑ m : F, ((yN (Sum.inl m) : ℚ) - (yN (Sum.inr (Sum.inl m)) : ℚ)) *
            ((m.val.val j - m₀.val j : ℤ) : ℚ) +
            ∑ m : R, ((yN (Sum.inr (Sum.inr m)) : ℚ) + if m.val = m₁ then (D : ℚ) else 0) *
              ((m.val.val j - m₀.val j : ℤ) : ℚ) = 0 := by
          have h1 : (D : ℚ) * (Aᵀ *ᵥ y) j =
              ∑ m : F, ((yN (Sum.inl m) : ℚ) - (yN (Sum.inr (Sum.inl m)) : ℚ)) *
                ((m.val.val j - m₀.val j : ℤ) : ℚ) +
              ∑ m : R, (yN (Sum.inr (Sum.inr m)) : ℚ) * ((m.val.val j - m₀.val j : ℤ) : ℚ) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
              Finset.mul_sum, mul_add]
            rw [← add_assoc, ← Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp only [A]
              rw [hyN_cast (Sum.inl m), hyN_cast (Sum.inr (Sum.inl m))]
              ring
            · refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp only [A]
              rw [hyN_cast (Sum.inr (Sum.inr m))]
              ring
          have h2 : ∑ m : R, (if m.val = m₁ then (D : ℚ) else 0) *
              ((m.val.val j - m₀.val j : ℤ) : ℚ) = (D : ℚ) * (-c j) := by
            rw [Finset.sum_eq_single (⟨m₁, hm₁R⟩ : R)]
            · simp [c]
            · intro b _ hb
              have hne : b.val ≠ m₁ := fun hEq ↦ hb (Subtype.ext hEq)
              simp [hne]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          have hRsplit : ∑ m : R, ((yN (Sum.inr (Sum.inr m)) : ℚ) +
              if m.val = m₁ then (D : ℚ) else 0) * ((m.val.val j - m₀.val j : ℤ) : ℚ) =
              ∑ m : R, (yN (Sum.inr (Sum.inr m)) : ℚ) * ((m.val.val j - m₀.val j : ℤ) : ℚ) +
              ∑ m : R, (if m.val =
                  m₁ then (D : ℚ) else 0) * ((m.val.val j - m₀.val j : ℤ) : ℚ) := by
            simp_rw [add_mul, Finset.sum_add_distrib]
          rw [hRsplit, h2, ← add_assoc, ← h1]
          linarith
        have hpart : (Finset.univ : Finset S) = F ∪ R := by ext m; simp [R]
        rw [Int.cast_sum, hpart, Finset.sum_union disjoint_sdiff_self_right,
          ← Finset.sum_attach F, ← Finset.sum_attach R]
        convert hFsum using 2
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [aZ, m.property, ↓reduceDIte]
          push_cast; rfl
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hnotF : m.val ∉ F := (Finset.mem_sdiff.mp m.property).2
          simp only [aZ, hnotF, ↓reduceDIte]
          split_ifs <;> push_cast <;> rfl
      obtain ⟨z, w, hz_def, hw_def, hdeg_eq, hexp_eq⟩ := balanced_nat_split m₀ aZ haZ_sum
      have hprod := hα_mult z w hdeg_eq hexp_eq
      have hLHS : ∏ m : S, (α m) ^ (z m) = 0 := by
        have hm₁_notF : m₁ ∉ F := (Finset.mem_sdiff.mp hm₁R).2
        have hαm₁ : α m₁ = 0 := by
          have hnot : ¬ (0 < α m₁) := fun hpos ↦
            hm₁_notF (Finset.mem_filter.mpr ⟨Finset.mem_univ m₁, hpos⟩)
          linarith [hα_nn m₁]
        have hzm₁ : 0 < z m₁ := by
          have ha_pos : (D : ℤ) ≤ aZ m₁ := by
            simp only [aZ, hm₁_notF, ↓reduceDIte, ↓reduceIte]
            omega
          rw [hz_def m₁]
          omega
        exact Finset.prod_eq_zero (Finset.mem_univ m₁) (by rw [hαm₁, zero_pow hzm₁.ne'])
      have hRHS : 0 < ∏ m : S, (α m) ^ (w m) := by
        refine Finset.prod_pos fun m _ ↦ ?_
        by_cases hmF : m ∈ F
        · exact pow_pos (Finset.mem_filter.mp hmF).2 _
        · have hwm0 : w m = 0 := by
            have hm_ne : m ≠ m₀ := fun hEq ↦ hmF (hEq ▸ hm₀F)
            have ha_nn : 0 ≤ aZ m := by
              simp only [aZ, hmF, ↓reduceDIte]
              split_ifs <;> omega
            rw [hw_def m]
            simp only [hm_ne, ↓reduceIte, add_zero]
            omega
          rw [hwm0, pow_zero]
          exact zero_lt_one
      linarith
    let vRat : R → (Fin k → ℚ) := fun m₁ ↦ Classical.choose (hex_v m₁.val m₁.property)
    have hvRat_spec : ∀ m₁ : R,
        (∀ m ∈ F, ∑ j : Fin k, ((m.val j - m₀.val j : ℤ) : ℚ) * vRat m₁ j = 0) ∧
        (∀ m ∈ R, ∑ j : Fin k, ((m.val j - m₀.val j : ℤ) : ℚ) * vRat m₁ j ≤ 0) ∧
        ∑ j : Fin k, ((m₁.val.val j - m₀.val j : ℤ) : ℚ) * vRat m₁ j < 0 :=
      fun m₁ ↦ Classical.choose_spec (hex_v m₁.val m₁.property)
    let v : Fin k → ℝ := fun j ↦ ∑ m₁ : R, (vRat m₁ j : ℝ)
    have hv_F : ∀ m ∈ F, laurentWeight v m.val = laurentWeight v m₀.val := by
      intro m hm
      have hdiff : laurentWeight v m.val - laurentWeight v m₀.val = 0 := by
        calc
          laurentWeight v m.val - laurentWeight v m₀.val
              = ∑ j : Fin k, v j * ((m.val j - m₀.val j : ℤ) : ℝ) := by
                simp only [laurentWeight_def, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
          _ = ∑ m₁ : R, ((∑ j : Fin k, ((m.val j - m₀.val j : ℤ) : ℚ) * vRat m₁ j : ℚ) : ℝ) := by
                simp only [v, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := Finset.sum_eq_zero fun m₁ _ ↦ by rw [(hvRat_spec m₁).1 m hm, Rat.cast_zero]
      linarith
    have hv_R : ∀ m ∈ R, laurentWeight v m.val < laurentWeight v m₀.val := by
      intro m hm
      have hdiff : laurentWeight v m.val - laurentWeight v m₀.val < 0 := by
        calc
          laurentWeight v m.val - laurentWeight v m₀.val
              = ∑ j : Fin k, v j * ((m.val j - m₀.val j : ℤ) : ℝ) := by
                simp only [laurentWeight_def, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
          _ = ∑ m₁ : R, ((∑ j : Fin k, ((m.val j - m₀.val j : ℤ) : ℚ) * vRat m₁ j : ℚ) : ℝ) := by
                simp only [v, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ < ∑ _m₁ : R, (0 : ℝ) := by
                refine Finset.sum_lt_sum (fun m₁ _ ↦ ?_) ⟨⟨m, hm⟩, Finset.mem_univ _, ?_⟩
                · exact_mod_cast (hvRat_spec m₁).2.1 m hm
                · exact_mod_cast (hvRat_spec ⟨m, hm⟩).2.2
          _ = 0 := Finset.sum_const_zero
      linarith
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨m₁, hm₁R⟩ := hR_ne
      have hlt := hv_R m₁ hm₁R
      simp [hv0, laurentWeight_def] at hlt
    have hv_deg : laurentWeightedDeg v f = laurentWeight v m₀.val := by
      apply le_antisymm
      · rw [laurentWeightedDeg_le_iff v hf0]
        intro m hm
        by_cases hmF : (⟨m, hm⟩ : S) ∈ F
        · exact (hv_F ⟨m, hm⟩ hmF).le
        · exact (hv_R ⟨m, hm⟩ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmF⟩)).le
      · exact le_laurentWeightedDeg v m₀.property
    have hinit_pos := hinit v hv_ne
    have hF_coeff_pos : ∀ m ∈ F, 0 < f.coeff m.val := by
      intro m hm
      have hnn : 0 ≤ (laurentInitialForm v f).coeff m.val := hinit_pos.1 m.val
      rw [coeff_laurentInitialForm] at hnn
      simp only [(hv_F m hm).trans hv_deg.symm, ↓reduceIte] at hnn
      exact lt_of_le_of_ne hnn (Ne.symm (Finsupp.mem_support_iff.mp m.property))
    have hsum_pos : 0 < ∑ m : S, f.coeff m.val * α m := by
      have hpart : (Finset.univ : Finset S) = F ∪ R := by ext m; simp [R]
      rw [hpart, Finset.sum_union disjoint_sdiff_self_right]
      have hR0 : ∑ m ∈ R, f.coeff m.val * α m = 0 := Finset.sum_eq_zero fun m hm ↦ by
        have hnotF : m ∉ F := (Finset.mem_sdiff.mp hm).2
        have hα0 : α m = 0 := by
          have : ¬ (0 < α m) := fun hpos ↦
            hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpos⟩)
          linarith [hα_nn m]
        rw [hα0, mul_zero]
      rw [hR0, add_zero]
      exact Finset.sum_pos (fun m hm ↦ mul_pos (hF_coeff_pos m hm)
        (Finset.mem_filter.mp hm).2) ⟨m₀, hm₀F⟩
    linarith
  · -- Case 2: `R = ∅`, so `∀ m : S, 0 < α m`. Express `log (α m)` as an affine function of `m`.
    have hα_pos : ∀ m : S, 0 < α m := fun m ↦ by
      by_contra hle
      exact hR_ne ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, fun hmF ↦
        hle (Finset.mem_filter.mp hmF).2⟩⟩
    let M : Matrix (Fin k) S ℚ := fun j m ↦ ((m.val j - m₀.val j : ℤ) : ℚ)
    let y : S → ℝ := fun m ↦ Real.log (α m) - Real.log (α m₀)
    have hy_rat : ∀ z : S → ℚ, M *ᵥ z = 0 → ∑ m : S, (z m : ℝ) * y m = 0 := by
      intro z hz
      let D : ℕ := ∏ m : S, (z m).den
      have hD_pos : 0 < D := Finset.prod_pos fun m _ ↦ (z m).pos
      have hD_dvd : ∀ m : S, (z m).den ∣ D := fun m ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ m)
      let aZ : S → ℤ := fun m ↦ (z m).num * ((D / (z m).den : ℕ) : ℤ)
      have haZ_cast : ∀ m : S, (aZ m : ℚ) = (D : ℚ) * z m := by
        intro m
        have hdiv : ((D / (z m).den : ℕ) : ℚ) = (D : ℚ) / ((z m).den : ℚ) :=
          Nat.cast_div (hD_dvd m) (Nat.cast_ne_zero.mpr (z m).pos.ne')
        calc
          (aZ m : ℚ) = ((z m).num : ℚ) * ((D : ℚ) / ((z m).den : ℚ)) := by
            simp only [aZ, Int.cast_mul, Int.cast_natCast, hdiv]
          _ = (D : ℚ) * (((z m).num : ℚ) / ((z m).den : ℚ)) := by ring
          _ = (D : ℚ) * z m := by rw [Rat.num_div_den]
      have haZ_exp : ∀ j : Fin k, ∑ m : S, aZ m * (m.val j - m₀.val j) = 0 := by
        intro j
        suffices hq : ((∑ m : S, aZ m * (m.val j - m₀.val j) : ℤ) : ℚ) = 0 from
          Int.cast_eq_zero.mp hq
        have hj := congrFun hz j
        simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply] at hj
        calc
          ((∑ m : S, aZ m * (m.val j - m₀.val j) : ℤ) : ℚ)
              = (D : ℚ) * ∑ m : S, ((m.val j - m₀.val j : ℤ) : ℚ) * z m := by
                rw [Int.cast_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Int.cast_mul, haZ_cast m]
                ring
          _ = 0 := by rw [hj, mul_zero]
      obtain ⟨p, q, hp_def, hq_def, hdeg_eq, hexp_eq⟩ := balanced_nat_split m₀ aZ haZ_exp
      have hprod := hα_mult p q hdeg_eq hexp_eq
      have hlog := congrArg Real.log hprod
      rw [Real.log_prod fun m _ ↦ (pow_pos (hα_pos m) _).ne',
        Real.log_prod fun m _ ↦ (pow_pos (hα_pos m) _).ne'] at hlog
      simp_rw [Real.log_pow] at hlog
      have haZ_log : ∑ m : S, (aZ m : ℝ) * y m = 0 := by
        have hdiff : ∑ m : S, ((p m : ℝ) - (q m : ℝ)) * Real.log (α m) = 0 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          linarith
        let Sp : ℕ := ∑ m : S, (aZ m).toNat
        let Sq : ℕ := ∑ m : S, (-aZ m).toNat
        have hsplitR : ∀ m : S, (aZ m : ℝ) = ((aZ m).toNat : ℝ) - ((-aZ m).toNat : ℝ) := fun m ↦ by
          have hZ : (((aZ m).toNat : ℤ) - ((-aZ m).toNat : ℤ)) = aZ m := by omega
          have hR : ((((aZ m).toNat : ℤ) - ((-aZ m).toNat : ℤ) : ℤ) : ℝ) = (aZ m : ℝ) := by
            exact_mod_cast hZ
          push_cast at hR; linarith
        have hSqSp : (Sq : ℝ) - (Sp : ℝ) = -∑ m : S, (aZ m : ℝ) := by
          simp only [Sp, Sq, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ by linarith [hsplitR m]
        calc
          ∑ m : S, (aZ m : ℝ) * y m
              = ∑ m : S, (aZ m : ℝ) * Real.log (α m) -
                  (∑ m : S, (aZ m : ℝ)) * Real.log (α m₀) := by
                simp only [y, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = ∑ m : S, (((aZ m).toNat : ℝ) - ((-aZ m).toNat : ℝ)) * Real.log (α m) +
                ((Sq : ℝ) - (Sp : ℝ)) * Real.log (α m₀) := by
                rw [hSqSp]; simp_rw [hsplitR]; ring
          _ = ∑ m : S, ((p m : ℝ) - (q m : ℝ)) * Real.log (α m) := by
                have hsum : ∑ m : S, ((p m : ℝ) - (q m : ℝ)) * Real.log (α m) =
                    ∑ m : S, ((((aZ m).toNat : ℝ) - ((-aZ m).toNat : ℝ)) * Real.log (α m) +
                      (if m = m₀ then (Sq : ℝ) - (Sp : ℝ) else 0) * Real.log (α m)) := by
                  refine Finset.sum_congr rfl fun m _ ↦ ?_
                  rw [hp_def m, hq_def m]
                  split_ifs <;> simp only [Sp, Sq, Nat.cast_add, Nat.cast_sum] <;> ring
                rw [hsum, Finset.sum_add_distrib]
                congr 1
                rw [Finset.sum_eq_single m₀]
                · simp
                · intro b _ hb; simp [hb]
                · intro hnot; exact (hnot (Finset.mem_univ m₀)).elim
          _ = 0 := hdiff
      have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have hmul : (D : ℝ) * ∑ m : S, (z m : ℝ) * y m = 0 := by
        rw [Finset.mul_sum]
        convert haZ_log using 2 with m
        have hcast : ((aZ m : ℚ) : ℝ) = ((D : ℚ) * z m : ℝ) := by
          exact_mod_cast haZ_cast m
        simp only [Rat.cast_intCast, Rat.cast_natCast] at hcast
        rw [hcast]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hD_ne
    have hy_real := mem_ker_real_eq_span_rat M y hy_rat
    let Mℝ : Matrix (Fin k) S ℝ := M.map (Rat.cast : ℚ → ℝ)
    let Aℝ : Matrix (Fin k ⊕ Fin k) S ℝ := fun r m ↦
      match r with
      | Sum.inl j => Mℝ j m
      | Sum.inr j => -Mℝ j m
    have hfarkas_rhs : ∀ lam : S → ℝ, Aℝ *ᵥ lam ≤ 0 → y ⬝ᵥ lam ≤ 0 := by
      intro lam hlam
      have hM0 : Mℝ *ᵥ lam = 0 := by
        ext j
        have h1 : (Aℝ *ᵥ lam) (Sum.inl j) ≤ 0 := hlam (Sum.inl j)
        have h2 : (Aℝ *ᵥ lam) (Sum.inr j) ≤ 0 := hlam (Sum.inr j)
        simp only [Matrix.mulVec, dotProduct, Aℝ, neg_mul, Finset.sum_neg_distrib] at h1 h2
        change (Mℝ *ᵥ lam) j = 0
        simp only [Matrix.mulVec, dotProduct]
        linarith
      have h0 := hy_real lam hM0
      have hcomm : y ⬝ᵥ lam = ∑ m : S, lam m * y m := by
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      rw [hcomm, h0]
    obtain ⟨uPair, _, huPair_eq⟩ := (Matrix.farkas_homogeneous Aℝ y).mpr hfarkas_rhs
    let w : Fin k → ℝ := fun j ↦ uPair (Sum.inl j) - uPair (Sum.inr j)
    have hy_eq : ∀ m : S, Real.log (α m) - Real.log (α m₀) =
        laurentWeight w m.val - laurentWeight w m₀.val := by
      intro m
      have hm := congrFun huPair_eq m
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type, y] at hm
      rw [← hm]
      simp only [laurentWeight_def, w, Aℝ, Mℝ, Matrix.map_apply]
      simp only [M, Int.cast_sub]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    let a : Fin k → ℝ := fun j ↦ Real.exp (w j)
    have ha_pos : ∀ j : Fin k, 0 < a j := fun j ↦ Real.exp_pos (w j)
    let c₀ : ℝ := α m₀ * Real.exp (-laurentWeight w m₀.val)
    have hc₀_pos : 0 < c₀ := mul_pos (hα_pos m₀) (Real.exp_pos _)
    have hα_eval : ∀ m : S, α m = c₀ * ∏ j : Fin k, (a j) ^ (m.val j) := by
      intro m
      have hexp := congrArg Real.exp (hy_eq m)
      rw [Real.exp_sub, Real.exp_log (hα_pos m), Real.exp_log (hα_pos m₀), Real.exp_sub] at hexp
      have hprod_exp : ∏ j : Fin k, (a j) ^ (m.val j) = Real.exp (laurentWeight w m.val) := by
        simp only [a, laurentWeight_def, Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Real.rpow_intCast, ← Real.exp_mul]
      rw [hprod_exp]
      have hdiv : α m = α m₀ * (Real.exp (laurentWeight w m.val) /
          Real.exp (laurentWeight w m₀.val)) := by
        have hpos₀ := (hα_pos m₀).ne'
        field_simp [hpos₀] at hexp ⊢
        linarith
      rw [hdiv]
      simp only [c₀, Real.exp_neg]
      ring
    have hsum_eval : ∑ m : S, f.coeff m.val * α m = c₀ * AddMonoidAlgebra.evalLaurent a f := by
      rw [AddMonoidAlgebra.evalLaurent_def, Finsupp.sum, Finset.mul_sum, ← Finset.sum_attach S]
      rw [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hα_eval m]
      ring
    have heval_pos : 0 < c₀ * AddMonoidAlgebra.evalLaurent a f :=
      mul_pos hc₀_pos (heval a ha_pos)
    linarith

/-- **Handelman's positivity theorem (positive-face form for Laurent polynomials).**
If a real Laurent polynomial `f` is strictly positive on `(0, ∞)^k` and every directional initial
form `laurentInitialForm v f` (`v ≠ 0`) is coefficientwise positive, then there exists a positive
Laurent polynomial `u` such that `u * f` is coefficientwise positive. -/
theorem exists_pos_mul_isPosLaurent_of_eval_pos_of_initialForm_pos
    (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
    (heval : ∀ a : Fin k → ℝ, (∀ j, 0 < a j) → 0 < AddMonoidAlgebra.evalLaurent a f)
    (hinit : ∀ v : Fin k → ℝ, v ≠ 0 →
      AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v f)) :
    ∃ u : AddMonoidAlgebra ℝ (Fin k →₀ ℤ),
      AddMonoidAlgebra.IsPosLaurent u ∧ AddMonoidAlgebra.IsPosLaurent (u * f) := by
  classical
  have hf0 : f ≠ 0 := by
    intro h0
    have hpos := heval (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    rw [h0, AddMonoidAlgebra.evalLaurent_zero] at hpos
    exact lt_irrefl 0 hpos
  let S : Finset (Fin k →₀ ℤ) := f.coeff.support
  have hS_ne : S.Nonempty := by
    rw [Finsupp.support_nonempty_iff, ne_eq, AddMonoidAlgebra.coeff_eq_zero]
    exact hf0
  let u : AddMonoidAlgebra ℝ (Fin k →₀ ℤ) := ∑ m ∈ S, AddMonoidAlgebra.single m (1 : ℝ)
  have hu_pos : AddMonoidAlgebra.IsPosLaurent u :=
    isPosLaurent_finset_sum S (fun m ↦ AddMonoidAlgebra.single m (1 : ℝ)) hS_ne fun m _ ↦
      AddMonoidAlgebra.isPosLaurent_single_iff.mpr zero_lt_one
  let L := Localization.Away u
  let uSub : Submonoid.powers u := ⟨u, Submonoid.mem_powers u⟩
  let uPow : ℕ → Submonoid.powers u := fun d ↦ ⟨u ^ d, ⟨d, rfl⟩⟩
  let gen : (Fin k →₀ ℤ) → L := fun m ↦
    IsLocalization.mk' L (AddMonoidAlgebra.single m (1 : ℝ)) uSub
  let B : Subalgebra ℝ L := Algebra.adjoin ℝ (gen '' (S : Set (Fin k →₀ ℤ)))
  let evalOneR : AddMonoidAlgebra ℝ (Fin k →₀ ℤ) →+* ℝ :=
    { toFun := AddMonoidAlgebra.evalLaurent (fun _ ↦ 1)
      map_one' := by
        change AddMonoidAlgebra.evalLaurent (fun _ ↦ 1) (AddMonoidAlgebra.single 0 (1 : ℝ)) = 1
        simp [AddMonoidAlgebra.evalLaurent_def]
      map_mul' := fun x y ↦ AddMonoidAlgebra.evalLaurent_mul (fun _ ↦ one_ne_zero) x y
      map_zero' := AddMonoidAlgebra.evalLaurent_zero (fun _ ↦ 1)
      map_add' := fun x y ↦ AddMonoidAlgebra.evalLaurent_add (fun _ ↦ 1) x y }
  have hevalOneR_unit : ∀ y : Submonoid.powers u, IsUnit (evalOneR y) := by
    rintro ⟨_, d, rfl⟩
    rw [map_pow]
    have hpos := AddMonoidAlgebra.evalLaurent_pos_of_isPosLaurent
      (a := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hu_pos
    exact (pow_pos hpos d).ne'.isUnit
  let evalOneL : L →+* ℝ := IsLocalization.lift hevalOneR_unit
  let Pset : Set B :=
    { b : B | ∃ (d : ℕ) (g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)),
      AddMonoidAlgebra.IsNonnegLaurent g ∧
        (b : L) = IsLocalization.mk' L g (uPow d) }
  have hP_zero : (0 : B) ∈ Pset := ⟨0, 0, fun _ ↦ le_rfl, by simp [uPow]⟩
  have hP_one : (1 : B) ∈ Pset := by
    refine ⟨0, 1, fun m ↦ ?_, by simp [uPow]⟩
    change 0 ≤ (AddMonoidAlgebra.single (0 : Fin k →₀ ℤ) (1 : ℝ)).coeff m
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hP_add : ∀ {x y : B}, x ∈ Pset → y ∈ Pset → x + y ∈ Pset := by
    rintro x y ⟨d₁, g₁, hg₁, hx⟩ ⟨d₂, g₂, hg₂, hy⟩
    refine ⟨d₁ + d₂, g₁ * u ^ d₂ + g₂ * u ^ d₁,
      isNonnegLaurent_add (isNonnegLaurent_mul hg₁ (isNonnegLaurent_pow hu_pos.1 d₂))
        (isNonnegLaurent_mul hg₂ (isNonnegLaurent_pow hu_pos.1 d₁)), ?_⟩
    change (x : L) + (y : L) = _
    rw [hx, hy, ← IsLocalization.mk'_add]
    congr 1
    ext; simp [uPow, pow_add]
  have hP_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ {x : B}, x ∈ Pset → c • x ∈ Pset := by
    rintro c hc x ⟨d, g, hg, hx⟩
    refine ⟨d, c • g, isNonnegLaurent_smul hc hg, ?_⟩
    change c • (x : L) = _
    rw [hx, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply ℝ (AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) L c,
      ← IsLocalization.mk'_one (M := Submonoid.powers u) L (algebraMap ℝ _ c),
      ← IsLocalization.mk'_mul]
    congr 1
    ext; simp [uPow]
  have hP_mul : ∀ {x y : B}, x ∈ Pset → y ∈ Pset → x * y ∈ Pset := by
    rintro x y ⟨d₁, g₁, hg₁, hx⟩ ⟨d₂, g₂, hg₂, hy⟩
    refine ⟨d₁ + d₂, g₁ * g₂, isNonnegLaurent_mul hg₁ hg₂, ?_⟩
    change (x : L) * (y : L) = _
    rw [hx, hy, ← IsLocalization.mk'_mul]
    congr 1
    ext; simp [uPow, pow_add]
  let P : PointedCone ℝ B :=
    { carrier := Pset
      zero_mem' := hP_zero
      add_mem' := hP_add
      smul_mem' := fun ⟨c, hc⟩ _ hx ↦ hP_smul hc hx }
  have hP_scalar : ∀ c : ℝ, c • (1 : B) ∈ P → 0 ≤ c := by
    rintro c ⟨d, g, hg, hx⟩
    have hnum : 0 ≤ evalOneR g :=
      evalLaurent_nonneg_of_isNonnegLaurent (fun _ ↦ zero_lt_one) hg
    have hden : 0 < evalOneR (uPow d) := by
      change 0 < evalOneR (u ^ d)
      rw [map_pow]
      exact pow_pos (AddMonoidAlgebra.evalLaurent_pos_of_isPosLaurent
        (a := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hu_pos) d
    have hmul : evalOneR g = evalOneR (uPow d) * evalOneL (IsLocalization.mk' L g (uPow d)) :=
      (IsLocalization.lift_mk'_spec hevalOneR_unit g _ (uPow d)).mp rfl
    have hval : evalOneL ((c • (1 : B) : B) : L) = c := by
      have hcL : ((c • (1 : B) : B) : L) =
          IsLocalization.mk' L (algebraMap ℝ (AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) c)
            (1 : Submonoid.powers u) := by
        change c • (1 : L) = _
        rw [Algebra.smul_def, mul_one,
          IsScalarTower.algebraMap_apply ℝ (AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) L c,
          IsLocalization.mk'_one (M := Submonoid.powers u)]
      rw [hcL]
      have hsp : evalOneR (algebraMap ℝ (AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) c) =
          evalOneR (1 : Submonoid.powers u) *
            evalOneL (IsLocalization.mk' L (algebraMap ℝ (AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) c)
              (1 : Submonoid.powers u)) :=
        (IsLocalization.lift_mk'_spec hevalOneR_unit
          (algebraMap ℝ (AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) c) _ 1).mp rfl
      simp only [OneMemClass.coe_one, map_one, one_mul] at hsp
      rw [← hsp]
      change AddMonoidAlgebra.evalLaurent (fun _ ↦ 1) (AddMonoidAlgebra.single 0 c) = c
      simp [AddMonoidAlgebra.evalLaurent_def]
    rw [← hx, hval] at hmul
    nlinarith
  have h1ne : (1 : B) ≠ 0 := by
    intro h0
    have := congrArg (fun x : B ↦ evalOneL (x : L)) h0
    simp at this
  let genB : (m : Fin k →₀ ℤ) → m ∈ S → B := fun m hm ↦
    ⟨gen m, Algebra.subset_adjoin ⟨m, hm, rfl⟩⟩
  have hgenB_mem : ∀ m (hm : m ∈ S), genB m hm ∈ P := by
    intro m hm
    refine ⟨1, AddMonoidAlgebra.single m (1 : ℝ),
      (AddMonoidAlgebra.isPosLaurent_single_iff.mpr zero_lt_one).1, ?_⟩
    change IsLocalization.mk' L (AddMonoidAlgebra.single m (1 : ℝ)) uSub =
      IsLocalization.mk' L (AddMonoidAlgebra.single m (1 : ℝ)) (uPow 1)
    congr 1; ext; simp [uSub, uPow]
  have hgenB_sub_one : ∀ m (hm : m ∈ S), (1 : B) - genB m hm ∈ P := by
    intro m hm
    refine ⟨1, ∑ m' ∈ S.erase m, AddMonoidAlgebra.single m' (1 : ℝ), fun e ↦ ?_, ?_⟩
    · rw [coeff_finset_sum_apply]
      exact Finset.sum_nonneg fun m' _ ↦
        (AddMonoidAlgebra.isPosLaurent_single_iff.mpr zero_lt_one).1 e
    · change (1 : L) - gen m = _
      have h1 : (1 : L) = IsLocalization.mk' L u uSub :=
        (IsLocalization.mk'_self' L (x := uSub)).symm
      rw [h1, show gen m = IsLocalization.mk' L (AddMonoidAlgebra.single m (1 : ℝ)) uSub from rfl,
        sub_eq_add_neg, ← IsLocalization.mk'_neg, ← IsLocalization.mk'_add,
        IsLocalization.mk'_eq_iff_eq]
      simp only [uSub, uPow, pow_one, Submonoid.coe_mul]
      have hu_split : u = AddMonoidAlgebra.single m (1 : ℝ) +
          ∑ m' ∈ S.erase m, AddMonoidAlgebra.single m' (1 : ℝ) :=
        (Finset.add_sum_erase S (fun m' ↦ AddMonoidAlgebra.single m' (1 : ℝ)) hm).symm
      congr 1
      rw [hu_split]
      ring
  have hsum_genB : ∑ m ∈ S.attach, genB m.val m.property = (1 : B) := by
    apply Subtype.ext
    change B.val (∑ m ∈ S.attach, genB m.val m.property) = (1 : L)
    rw [map_sum]
    change ∑ m ∈ S.attach, gen m.val = (1 : L)
    rw [Finset.sum_attach S (fun m ↦ gen m)]
    have hsum_mk : ∀ t : Finset (Fin k →₀ ℤ),
        ∑ m ∈ t, IsLocalization.mk' L (AddMonoidAlgebra.single m (1 : ℝ)) uSub =
          IsLocalization.mk' L (∑ m ∈ t, AddMonoidAlgebra.single m (1 : ℝ)) uSub := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← IsLocalization.mk'_add,
          IsLocalization.mk'_eq_iff_eq]
        simp only [uSub, Submonoid.coe_mul]
        congr 1; ring
    rw [hsum_mk S]
    exact IsLocalization.mk'_self' L (x := uSub)
  have hbound : ∀ x : B, ∃ C : ℝ, 0 ≤ C ∧ C • (1 : B) - x ∈ P ∧ C • (1 : B) + x ∈ P := by
    have h1smul : (1 : ℝ) • (1 : B) = 1 :=
      Subtype.ext (by change (1 : ℝ) • (1 : L) = 1; rw [one_smul])
    have hhalf2 : (algebraMap ℝ L) (1 / 2 : ℝ) * 2 = 1 := by
      rw [show (2 : L) = (algebraMap ℝ L) 2 from (map_ofNat (algebraMap ℝ L) 2).symm, ← map_mul]
      norm_num
    intro x
    refine Algebra.adjoin_induction
      (p := fun y (hy : y ∈ B) ↦ ∃ C : ℝ, 0 ≤ C ∧
        C • (1 : B) - ⟨y, hy⟩ ∈ P ∧ C • (1 : B) + ⟨y, hy⟩ ∈ P)
      ?_ ?_ ?_ ?_ x.property
    · rintro y ⟨m, hm, rfl⟩
      refine ⟨1, zero_le_one, ?_, ?_⟩
      · rw [h1smul]; exact hgenB_sub_one m hm
      · rw [h1smul]; exact hP_add hP_one (hgenB_mem m hm)
    · intro c
      refine ⟨|c|, abs_nonneg c, ?_, ?_⟩
      · have hsub : |c| • (1 : B) - ⟨algebraMap ℝ L c, B.algebraMap_mem c⟩ =
            (|c| - c) • (1 : B) := by
          apply Subtype.ext
          change |c| • (1 : L) - algebraMap ℝ L c = (|c| - c) • (1 : L)
          rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, map_sub]
        rw [hsub]
        exact hP_smul (sub_nonneg.mpr (le_abs_self c)) hP_one
      · have hadd : |c| • (1 : B) + ⟨algebraMap ℝ L c, B.algebraMap_mem c⟩ =
            (|c| + c) • (1 : B) := by
          apply Subtype.ext
          change |c| • (1 : L) + algebraMap ℝ L c = (|c| + c) • (1 : L)
          rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, map_add]
        rw [hadd]
        exact hP_smul (by linarith [neg_le_abs c]) hP_one
    · rintro y z hy hz ⟨Cy, hCy0, hCy_sub, hCy_add⟩ ⟨Cz, hCz0, hCz_sub, hCz_add⟩
      refine ⟨Cy + Cz, add_nonneg hCy0 hCz0, ?_, ?_⟩
      · have hid : (Cy + Cz) • (1 : B) - ⟨y + z, B.add_mem hy hz⟩ =
            (Cy • (1 : B) - ⟨y, hy⟩) + (Cz • (1 : B) - ⟨z, hz⟩) := by
          apply Subtype.ext
          change (Cy + Cz) • (1 : L) - (y + z) = (Cy • (1 : L) - y) + (Cz • (1 : L) - z)
          simp only [Algebra.smul_def, mul_one, map_add]; ring
        rw [hid]; exact hP_add hCy_sub hCz_sub
      · have hid : (Cy + Cz) • (1 : B) + ⟨y + z, B.add_mem hy hz⟩ =
            (Cy • (1 : B) + ⟨y, hy⟩) + (Cz • (1 : B) + ⟨z, hz⟩) := by
          apply Subtype.ext
          change (Cy + Cz) • (1 : L) + (y + z) = (Cy • (1 : L) + y) + (Cz • (1 : L) + z)
          simp only [Algebra.smul_def, mul_one, map_add]; ring
        rw [hid]; exact hP_add hCy_add hCz_add
    · rintro y z hy hz ⟨Cy, hCy0, hCy_sub, hCy_add⟩ ⟨Cz, hCz0, hCz_sub, hCz_add⟩
      refine ⟨Cy * Cz, mul_nonneg hCy0 hCz0, ?_, ?_⟩
      · have hid : (Cy * Cz) • (1 : B) - ⟨y * z, B.mul_mem hy hz⟩ =
            ((1 / 2 : ℝ)) • ((Cy • (1 : B) + ⟨y, hy⟩) * (Cz • (1 : B) - ⟨z, hz⟩) +
              (Cy • (1 : B) - ⟨y, hy⟩) * (Cz • (1 : B) + ⟨z, hz⟩)) := by
          apply Subtype.ext
          change (Cy * Cz) • (1 : L) - y * z =
            (1 / 2 : ℝ) • ((Cy • (1 : L) + y) * (Cz • (1 : L) - z) +
              (Cy • (1 : L) - y) * (Cz • (1 : L) + z))
          simp only [Algebra.smul_def, mul_one, map_mul]
          calc
            (algebraMap ℝ L) Cy * (algebraMap ℝ L) Cz - y * z
                = ((algebraMap ℝ L) (1 / 2 : ℝ) * 2) *
                    ((algebraMap ℝ L) Cy * (algebraMap ℝ L) Cz - y * z) := by
                  rw [hhalf2, one_mul]
            _ = (algebraMap ℝ L) (1 / 2 : ℝ) *
                  (((algebraMap ℝ L) Cy + y) * ((algebraMap ℝ L) Cz - z) +
                    ((algebraMap ℝ L) Cy - y) * ((algebraMap ℝ L) Cz + z)) := by ring
        rw [hid]
        exact hP_smul (by norm_num) (hP_add (hP_mul hCy_add hCz_sub) (hP_mul hCy_sub hCz_add))
      · have hid : (Cy * Cz) • (1 : B) + ⟨y * z, B.mul_mem hy hz⟩ =
            ((1 / 2 : ℝ)) • ((Cy • (1 : B) + ⟨y, hy⟩) * (Cz • (1 : B) + ⟨z, hz⟩) +
              (Cy • (1 : B) - ⟨y, hy⟩) * (Cz • (1 : B) - ⟨z, hz⟩)) := by
          apply Subtype.ext
          change (Cy * Cz) • (1 : L) + y * z =
            (1 / 2 : ℝ) • ((Cy • (1 : L) + y) * (Cz • (1 : L) + z) +
              (Cy • (1 : L) - y) * (Cz • (1 : L) - z))
          simp only [Algebra.smul_def, mul_one, map_mul]
          calc
            (algebraMap ℝ L) Cy * (algebraMap ℝ L) Cz + y * z
                = ((algebraMap ℝ L) (1 / 2 : ℝ) * 2) *
                    ((algebraMap ℝ L) Cy * (algebraMap ℝ L) Cz + y * z) := by
                  rw [hhalf2, one_mul]
            _ = (algebraMap ℝ L) (1 / 2 : ℝ) *
                  (((algebraMap ℝ L) Cy + y) * ((algebraMap ℝ L) Cz + z) +
                    ((algebraMap ℝ L) Cy - y) * ((algebraMap ℝ L) Cz - z)) := by ring
        rw [hid]
        exact hP_smul (by norm_num) (hP_add (hP_mul hCy_add hCz_add) (hP_mul hCy_sub hCz_sub))
  let b₀ : B := ∑ m ∈ S.attach, (f.coeff m.val) • genB m.val m.property
  have hb₀_val : (b₀ : L) = IsLocalization.mk' L f uSub := by
    change B.val (∑ m ∈ S.attach, (f.coeff m.val) • genB m.val m.property) =
        IsLocalization.mk' L f uSub
    rw [map_sum]
    change ∑ m ∈ S.attach, (f.coeff m.val) • gen m.val = IsLocalization.mk' L f uSub
    rw [Finset.sum_attach S (fun m ↦ (f.coeff m) • gen m)]
    have hsmul_mk : ∀ m : Fin k →₀ ℤ,
        (f.coeff m) • gen m =
          IsLocalization.mk' L (AddMonoidAlgebra.single m (f.coeff m)) uSub := by
      intro m
      change (f.coeff m) • IsLocalization.mk' L (AddMonoidAlgebra.single m (1 : ℝ)) uSub = _
      rw [Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℝ (AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) L (f.coeff m),
        ← IsLocalization.mk'_one (M := Submonoid.powers u) L (algebraMap ℝ _ (f.coeff m)),
        ← IsLocalization.mk'_mul]
      congr 1
      · rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      · ext; simp
    simp_rw [hsmul_mk]
    have hsum_mk : ∀ t : Finset (Fin k →₀ ℤ),
        ∑ m ∈ t, IsLocalization.mk' L (AddMonoidAlgebra.single m (f.coeff m)) uSub =
          IsLocalization.mk' L (∑ m ∈ t, AddMonoidAlgebra.single m (f.coeff m)) uSub := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← IsLocalization.mk'_add,
          IsLocalization.mk'_eq_iff_eq]
        simp only [uSub, Submonoid.coe_mul]
        congr 1; ring
    rw [hsum_mk]
    congr 1
    symm
    ext m
    rw [coeff_finset_sum_apply]
    by_cases hm : m ∈ S
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [AddMonoidAlgebra.coeff_single, hbm]
      · intro hnot; exact (hnot hm).elim
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp hm
      · intro b hb
        have hbm : b ≠ m := fun hEq ↦ hm (hEq ▸ hb)
        simp [AddMonoidAlgebra.coeff_single, hbm]
  suffices hε : ∃ ε : ℝ, 0 < ε ∧ b₀ - ε • (1 : B) ∈ P by
    rcases hε with ⟨ε, hεpos, d, g, hg_nn, hbd⟩
    have hdiff_val : ((b₀ - ε • (1 : B) : B) : L) =
        IsLocalization.mk' L (f - ε • u) uSub := by
      change (b₀ : L) - ε • (1 : L) = _
      rw [hb₀_val,
        show (1 : L) = IsLocalization.mk' L u uSub from
          (IsLocalization.mk'_self' L (x := uSub)).symm,
        sub_eq_add_neg]
      have hsm : ε • IsLocalization.mk' L u uSub = IsLocalization.mk' L (ε • u) uSub := by
        rw [Algebra.smul_def,
          IsScalarTower.algebraMap_apply ℝ (AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) L ε,
          ← IsLocalization.mk'_one (M := Submonoid.powers u) L (algebraMap ℝ _ ε),
          ← IsLocalization.mk'_mul]
        congr 1
        · rw [← Algebra.smul_def]
        · ext; simp
      rw [hsm, ← IsLocalization.mk'_neg, ← IsLocalization.mk'_add, IsLocalization.mk'_eq_iff_eq]
      simp only [uSub, Submonoid.coe_mul]
      congr 1; ring
    rw [hdiff_val] at hbd
    obtain ⟨⟨_, r, rfl⟩, hEq⟩ := IsLocalization.eq.mp hbd
    simp only [uSub, uPow] at hEq
    have hmul_eq : u ^ (r + d) * f = ε • u ^ (r + d + 1) + u ^ (r + 1) * g := by
      have h2 : u ^ (r + d) * f - ε • u ^ (r + d + 1) = u ^ (r + 1) * g := by
        calc
          u ^ (r + d) * f - ε • u ^ (r + d + 1)
              = u ^ r * (u ^ d * (f - ε • u)) := by
                rw [pow_add, pow_succ, Algebra.smul_def, Algebra.smul_def]; ring
          _ = u ^ r * (u * g) := hEq
          _ = u ^ (r + 1) * g := by rw [pow_succ]; ring
      exact eq_add_of_sub_eq' h2
    refine ⟨u ^ (r + d), isPosLaurent_pow hu_pos (r + d), ?_⟩
    rw [hmul_eq]
    exact isPosLaurent_add_nonneg
      (isPosLaurent_smul hεpos (isPosLaurent_pow hu_pos (r + d + 1)))
      (isNonnegLaurent_mul (isNonnegLaurent_pow hu_pos.1 (r + 1)) hg_nn)
  by_contra hnoε
  push Not at hnoε
  obtain ⟨χ, hχ_add, hχ_smul, hχ_P, hχ_one, hχ_b₀, hχ_mul_unit⟩ :=
    exists_positive_extremal_le_zero P hP_one hP_mul hP_scalar h1ne hbound b₀ hnoε
  have hχ_mul : ∀ a x : B, χ (a * x) = χ a * χ x := by
    intro a
    refine Algebra.adjoin_induction
      (p := fun y (hy : y ∈ B) ↦ ∀ x : B, χ (⟨y, hy⟩ * x) = χ ⟨y, hy⟩ * χ x)
      ?_ ?_ ?_ ?_ a.property
    · rintro y ⟨m, hm, rfl⟩ x
      exact hχ_mul_unit (genB m hm) (hgenB_mem m hm) (hgenB_sub_one m hm) x
    · intro c x
      have hc : (⟨algebraMap ℝ L c, B.algebraMap_mem c⟩ : B) = c • (1 : B) := by
        apply Subtype.ext
        change algebraMap ℝ L c = c • (1 : L)
        rw [Algebra.smul_def, mul_one]
      rw [hc, smul_mul_assoc, one_mul, hχ_smul, hχ_smul, hχ_one, mul_one]
    · rintro y z hy hz ihy ihz x
      have hadd : (⟨y + z, B.add_mem hy hz⟩ : B) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [hadd, add_mul, hχ_add, hχ_add, ihy x, ihz x, add_mul]
    · rintro y z hy hz ihy ihz x
      have hmul : (⟨y * z, B.mul_mem hy hz⟩ : B) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [hmul, mul_assoc, ihy (⟨z, hz⟩ * x), ihz x, ihy ⟨z, hz⟩, mul_assoc]
  have hχ_pow : ∀ (a : B) (n : ℕ), χ (a ^ n) = (χ a) ^ n := by
    intro a n
    induction n with
    | zero => simp [hχ_one]
    | succ n ih => rw [pow_succ, pow_succ, hχ_mul, ih]
  have hχ_zero : χ 0 = 0 := by
    have h0 : (0 : ℝ) • (1 : B) = 0 :=
      Subtype.ext (by change (0 : ℝ) • (1 : L) = 0; rw [zero_smul])
    have h := hχ_smul 0 1
    rw [h0, zero_mul] at h
    exact h
  have hχ_finset_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → B),
      χ (∑ i ∈ s, g i) = ∑ i ∈ s, χ (g i) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty => simp [hχ_zero]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hχ_add, ih]
  have hχ_finset_prod : ∀ {ι : Type} (s : Finset ι) (g : ι → B),
      χ (∏ i ∈ s, g i) = ∏ i ∈ s, χ (g i) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty => simp [hχ_one]
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hχ_mul, ih]
  let α : S → ℝ := fun m ↦ χ (genB m.val m.property)
  refine handelman_character_contradiction f hf0 heval hinit α
    (fun m ↦ hχ_P _ (hgenB_mem m.val m.property)) ?_ ?_ ?_
  · calc
      ∑ m : S, α m = ∑ m ∈ S.attach, χ (genB m.val m.property) := by rw [Finset.univ_eq_attach]
      _ = χ (∑ m ∈ S.attach, genB m.val m.property) := (hχ_finset_sum _ _).symm
      _ = χ 1 := by rw [hsum_genB]
      _ = 1 := hχ_one
  · have hEq : ∑ m : S, f.coeff m.val * α m = χ b₀ := by
      calc
        ∑ m : S, f.coeff m.val * α m =
            ∑ m ∈ S.attach, χ ((f.coeff m.val) • genB m.val m.property) := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_congr rfl fun m _ ↦ (hχ_smul _ _).symm
        _ = χ b₀ := (hχ_finset_sum _ _).symm
    exact hEq ▸ hχ_b₀
  · intro z w hsum_deg hsum_exp
    have hprod_eq : ∀ e : S → ℕ,
        ((∏ m : S, (genB m.val m.property) ^ (e m) : B) : L) =
          IsLocalization.mk' L
            (AddMonoidAlgebra.single (∑ m : S, (e m : ℤ) • m.val) (1 : ℝ))
            (uPow (∑ m : S, e m)) := by
      intro e
      have h1 : ((∏ m : S, (genB m.val m.property) ^ (e m) : B) : L) =
          ∏ m : S, (IsLocalization.mk' L (AddMonoidAlgebra.single m.val (1 : ℝ)) uSub) ^ (e m) := by
        simp [genB, gen]
      rw [h1]
      have hpow : ∀ (m : S) (n : ℕ),
          (IsLocalization.mk' L (AddMonoidAlgebra.single m.val (1 : ℝ)) uSub) ^ n =
            IsLocalization.mk' L ((AddMonoidAlgebra.single m.val (1 : ℝ)) ^ n) (uPow n) := by
        intro m n
        induction n with
        | zero => simp [uPow]
        | succ n ih =>
          rw [pow_succ, pow_succ, ih, ← IsLocalization.mk'_mul]
          congr 1
      simp_rw [hpow]
      have hprod_mk : ∀ t : Finset S,
          ∏ m ∈ t, IsLocalization.mk' L ((AddMonoidAlgebra.single m.val (1 : ℝ)) ^ (e m))
              (uPow (e m)) =
            IsLocalization.mk' L
              (∏ m ∈ t, (AddMonoidAlgebra.single m.val (1 : ℝ)) ^ (e m))
              (uPow (∑ m ∈ t, e m)) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [uPow]
        | insert a t' ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
            ← IsLocalization.mk'_mul]
          congr 1; ext; simp [uPow, pow_add]
      rw [hprod_mk Finset.univ, single_finset_prod]
    have hB_eq : (∏ m : S, (genB m.val m.property) ^ (z m)) =
        (∏ m : S, (genB m.val m.property) ^ (w m)) := by
      apply Subtype.ext
      rw [hprod_eq z, hprod_eq w, hsum_deg, hsum_exp]
    have hχ_eq := congrArg χ hB_eq
    rw [hχ_finset_prod, hχ_finset_prod] at hχ_eq
    simpa [hχ_pow, α] using hχ_eq

/-- Tuple version of Handelman's theorem: given an `n`-tuple `F` of real Laurent polynomials
strictly positive on `(0, ∞)^k` with all directional initial forms positive, there exists a single
common positive Laurent polynomial `u` such that `u • F` is coefficientwise positive. -/
theorem exists_pos_smul_isPosLaurentTuple_of_eval_pos_of_initialForm_pos
    {n : ℕ} (F : Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
    (heval : ∀ a : Fin k → ℝ, (∀ j, 0 < a j) →
      ∀ i, 0 < AddMonoidAlgebra.evalLaurent a (F i))
    (hinit : ∀ v : Fin k → ℝ, v ≠ 0 →
      ∀ i, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v (F i))) :
    ∃ u : AddMonoidAlgebra ℝ (Fin k →₀ ℤ),
      AddMonoidAlgebra.IsPosLaurent u ∧
        AddMonoidAlgebra.IsPosLaurentTuple (u • F) := by
  classical
  have hex : ∀ i : Fin n, ∃ u : AddMonoidAlgebra ℝ (Fin k →₀ ℤ),
      AddMonoidAlgebra.IsPosLaurent u ∧ AddMonoidAlgebra.IsPosLaurent (u * F i) := fun i ↦
    exists_pos_mul_isPosLaurent_of_eval_pos_of_initialForm_pos (F i)
      (fun a ha ↦ heval a ha i) (fun v hv ↦ hinit v hv i)
  let uChoice : Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ) := fun i ↦ Classical.choose (hex i)
  have huChoice : ∀ i : Fin n,
      AddMonoidAlgebra.IsPosLaurent (uChoice i) ∧
        AddMonoidAlgebra.IsPosLaurent (uChoice i * F i) :=
    fun i ↦ Classical.choose_spec (hex i)
  let u : AddMonoidAlgebra ℝ (Fin k →₀ ℤ) := ∏ i : Fin n, uChoice i
  refine ⟨u, isPosLaurent_finset_prod Finset.univ uChoice fun i _ ↦ (huChoice i).1, fun i ↦ ?_⟩
  change AddMonoidAlgebra.IsPosLaurent (u * F i)
  have hsplit : u = (∏ j ∈ Finset.univ.erase i, uChoice j) * uChoice i := by
    rw [Finset.prod_erase_mul Finset.univ uChoice (Finset.mem_univ i)]
  rw [hsplit, mul_assoc]
  exact isPosLaurent_mul
    (isPosLaurent_finset_prod _ uChoice fun j _ ↦ (huChoice j).1)
    (huChoice i).2

end Handelman

end PaperLib
