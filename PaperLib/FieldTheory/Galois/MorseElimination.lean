module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic

import PaperLib.FieldTheory.Galois.CramerElimination
import PaperLib.FieldTheory.Separable.Regular
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Different.Separating
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Existence of Morse Separating Elements in Characteristic-Zero Function Fields

Over a field $K$ of characteristic zero, let $F / K$ be a one-variable algebraic function field
with exact constant field $K$, let $L / K$ be an algebraically closed algebraic extension, and let
$E = F \cdot L$ be their constant compositum. A transcendental element $t \in F$ is a *Morse
separating element* if its geometric extension $E / L(t)$ has only simple ramification: every place
of $E / L$ has ramification index at most $2$ over $L(t)$, and each fiber over a place of $L(t)$
contains at most one ramified place.

Choosing a high-degree reduced divisor $D$ on $F / K$ whose conorm $D_L$ on $E / L$ lies well inside
the asymptotic Riemann–Roch regime, this module constructs a $K$-rational section $t \in
\mathcal{L}(D)$ avoiding four Zariski-proper bad loci in $\mathcal{L}(D_L)$:

1. Sections failing to have a simple pole at some place of $\mathrm{supp}(D_L)$ (forcing $t$ to be
   unramified at infinity over $L(t)$).
2. Sections ramified at one of finitely many exceptional finite places $S_{\mathrm{exc}} \setminus
   \mathrm{supp}(D_L)$.
3. Sections with ramification index $\ge 3$ at some finite place outside $S_{\mathrm{exc}}$,
   eliminated via `MvPolynomial.exists_ne_zero_aeval_eq_zero_of_linear_system` with $k = 2$ and
   $\mathrm{trdeg}_L E = 1 < 2$.
4. Sections simultaneously ramified at two distinct places $Q_1 \neq Q_2$ outside $S_{\mathrm{exc}}$
   in the same fiber over $L(t)$, eliminated via
   `MvPolynomial.exists_ne_zero_aeval_eq_zero_of_linear_system` with $k = 3$ and
   $\mathrm{trdeg}_L \mathrm{Frac}(E \otimes_L E) \le 2 < 3$.

## Main declarations

- `TauCeti.IsFunctionField.exists_morse_element`: existence of a $K$-rational separating element
  $t \in F$ whose geometric base change $E / L(t)$ has ramification indices $\le 2$ and at most one
  ramified place per fiber over $L(t)$.

## References

* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).
-/

open scoped Cardinal IntermediateField TensorProduct

universe u

namespace TauCeti.IsFunctionField

open TauCeti TauCeti.AlgebraicGeometry

private lemma exists_linear_mvPolynomial_of_ne_top {L : Type u} [Field L] {p : ℕ}
    (U : Submodule L (Fin p → L)) (hU : U ≠ ⊤) :
    ∃ H : MvPolynomial (Fin p) L, H ≠ 0 ∧ ∀ c ∈ U, MvPolynomial.aeval c H = 0 := by
  classical
  obtain ⟨v, hvU⟩ : ∃ v : Fin p → L, v ∉ U := by
    by_contra hall
    push Not at hall
    exact hU (eq_top_iff.mpr fun v _ ↦ hall v)
  have hmk_ne : U.mkQ v ≠ 0 := by
    rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
    exact hvU
  have hinj_span : LinearMap.ker (LinearMap.toSpanSingleton L ((Fin p → L) ⧸ U) (U.mkQ v)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (smul_left_injective L hmk_ne)
  obtain ⟨g, hg⟩ :=
    (LinearMap.toSpanSingleton L ((Fin p → L) ⧸ U) (U.mkQ v)).exists_leftInverse_of_injective
      hinj_span
  let f : (Fin p → L) →ₗ[L] L := g.comp U.mkQ
  have hfv : f v ≠ 0 := by
    have hgv : g (U.mkQ v) = 1 := by
      simpa using LinearMap.congr_fun hg (1 : L)
    change g (U.mkQ v) ≠ 0
    rw [hgv]
    exact one_ne_zero
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin p, f (Pi.single j₁ 1) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hsum : v = ∑ j : Fin p, v j • Pi.single j (1 : L) := by
      ext i; simp [Pi.single_apply]
    have hfv0 : f v = 0 := by
      rw [hsum, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hall0 j, smul_zero]
    exact hfv hfv0
  let H : MvPolynomial (Fin p) L :=
    ∑ j : Fin p, MvPolynomial.C (f (Pi.single j 1)) * MvPolynomial.X j
  refine ⟨H, ?_, fun c hc ↦ ?_⟩
  · intro hH0
    have hc1 : H.coeff (Finsupp.single j₁ 1) = 0 := by rw [hH0]; rfl
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hc1
    exact hj₁ hc1
  · have hc_sum : c = ∑ j : Fin p, c j • Pi.single j (1 : L) := by
      ext i; simp [Pi.single_apply]
    have hfc : f c = 0 := by
      change g (U.mkQ c) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hc, map_zero]
    have haev : MvPolynomial.aeval c H = ∑ j : Fin p, c j * f (Pi.single j 1) := by
      simp only [H, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
    have hfc_sum : f c = ∑ j : Fin p, c j * f (Pi.single j 1) := by
      conv_lhs => rw [hc_sum]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [haev, ← hfc_sum, hfc]

private lemma exists_inj_det_ne_zero_fin2 {L : Type*} [Field L] {p : ℕ}
    (A : Matrix (Fin 2) (Fin p) L)
    (hsurj : Function.Surjective (fun c : Fin p → L ↦ fun i : Fin 2 ↦ ∑ j : Fin p, A i j * c j)) :
    ∃ ι : Fin 2 → Fin p, Function.Injective ι ∧ (A.submatrix id ι).det ≠ 0 := by
  obtain ⟨u, hu⟩ := hsurj ![1, 0]
  have hu0 : ∑ j : Fin p, A 0 j * u j = 1 := congrFun hu 0
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin p, A 0 j₀ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have h0 : ∑ j : Fin p, A 0 j * u j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hall0 j, zero_mul]
    exact one_ne_zero (hu0.symm.trans h0)
  obtain ⟨v, hv⟩ := hsurj ![0, 1]
  have hv0 : ∑ j : Fin p, A 0 j * v j = 0 := congrFun hv 0
  have hv1 : ∑ j : Fin p, A 1 j * v j = 1 := congrFun hv 1
  obtain ⟨j₁, hj₁₀, hdet⟩ : ∃ j₁ : Fin p, j₁ ≠ j₀ ∧ (A.submatrix id ![j₀, j₁]).det ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hzero_all : ∀ j : Fin p, A 0 j₀ * A 1 j - A 0 j * A 1 j₀ = 0 := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; ring
      · have hd := hall0 j hj
        simpa [Matrix.det_fin_two] using hd
    have hcomb : ∑ j : Fin p, (A 0 j₀ * A 1 j - A 0 j * A 1 j₀) * v j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hzero_all j, zero_mul]
    have hexp : ∑ j : Fin p, (A 0 j₀ * A 1 j - A 0 j * A 1 j₀) * v j =
        A 0 j₀ * (∑ j : Fin p, A 1 j * v j) - A 1 j₀ * (∑ j : Fin p, A 0 j * v j) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, hv1, hv0, mul_one, mul_zero, sub_zero] at hcomb
    exact hj₀ hcomb
  refine ⟨![j₀, j₁], ?_, hdet⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hj₁₀]

private lemma exists_inj_det_ne_zero_fin3 {L : Type*} [Field L] {p : ℕ}
    (A : Matrix (Fin 3) (Fin p) L)
    (hsurj : Function.Surjective (fun c : Fin p → L ↦ fun i : Fin 3 ↦ ∑ j : Fin p, A i j * c j)) :
    ∃ ι : Fin 3 → Fin p, Function.Injective ι ∧ (A.submatrix id ι).det ≠ 0 := by
  let A₂ : Matrix (Fin 2) (Fin p) L := fun i j ↦ A i.castSucc j
  have hsurj₂ : Function.Surjective
      (fun c : Fin p → L ↦ fun i : Fin 2 ↦ ∑ j : Fin p, A₂ i j * c j) := by
    intro w
    obtain ⟨u, hu⟩ := hsurj ![w 0, w 1, 0]
    refine ⟨u, ?_⟩
    ext i
    fin_cases i
    · exact congrFun hu 0
    · exact congrFun hu 1
  obtain ⟨ι₂, hι₂_inj, hdet₂⟩ := exists_inj_det_ne_zero_fin2 A₂ hsurj₂
  let j₀ : Fin p := ι₂ 0
  let j₁ : Fin p := ι₂ 1
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ absurd (hι₂_inj h) (by decide)
  let δ : L := A 0 j₀ * A 1 j₁ - A 0 j₁ * A 1 j₀
  have hδ : δ ≠ 0 := by
    rw [Matrix.det_fin_two] at hdet₂
    exact hdet₂
  obtain ⟨v, hv⟩ := hsurj ![0, 0, 1]
  have hv0 : ∑ j : Fin p, A 0 j * v j = 0 := congrFun hv 0
  have hv1 : ∑ j : Fin p, A 1 j * v j = 0 := congrFun hv 1
  have hv2 : ∑ j : Fin p, A 2 j * v j = 1 := congrFun hv 2
  obtain ⟨j₂, hj₂₀, hj₂₁, hdet₃⟩ :
      ∃ j₂ : Fin p, j₂ ≠ j₀ ∧ j₂ ≠ j₁ ∧ (A.submatrix id ![j₀, j₁, j₂]).det ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hd_all : ∀ j : Fin p, (A.submatrix id ![j₀, j₁, j]).det = 0 := fun j ↦ by
      by_cases h0 : j = j₀
      · subst h0; rw [Matrix.det_fin_three]; dsimp; ring
      · by_cases h1 : j = j₁
        · subst h1; rw [Matrix.det_fin_three]; dsimp; ring
        · exact hall0 j h0 h1
    let c₀ : L := A 1 j₀ * A 2 j₁ - A 1 j₁ * A 2 j₀
    let c₁ : L := A 0 j₁ * A 2 j₀ - A 0 j₀ * A 2 j₁
    have hd_lin : ∀ j : Fin p,
        (A.submatrix id ![j₀, j₁, j]).det = c₀ * A 0 j + c₁ * A 1 j + δ * A 2 j := fun j ↦ by
      rw [Matrix.det_fin_three]
      dsimp [c₀, c₁, δ]
      ring
    have hcomb : ∑ j : Fin p, (A.submatrix id ![j₀, j₁, j]).det * v j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hd_all j, zero_mul]
    have hexp : ∑ j : Fin p, (A.submatrix id ![j₀, j₁, j]).det * v j =
        c₀ * (∑ j : Fin p, A 0 j * v j) + c₁ * (∑ j : Fin p, A 1 j * v j) +
          δ * (∑ j : Fin p, A 2 j * v j) := by
      simp only [hd_lin, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hexp, hv0, hv1, hv2, mul_zero, mul_zero, mul_one, add_zero, zero_add] at hcomb
    exact hδ hcomb
  refine ⟨![j₀, j₁, j₂], ?_, hdet₃⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hj₀₁, Ne.symm hj₂₀, Ne.symm hj₂₁]

private lemma injective_tensorProduct_map_subalgebra {L E : Type u} [Field L] [CommRing E]
    [Algebra L E] (R₁ : Subalgebra L E) :
    Function.Injective (Algebra.TensorProduct.map R₁.val R₁.val) := by
  let i : R₁ →ₗ[L] E := R₁.val.toLinearMap
  have hi : LinearMap.ker i = ⊥ := LinearMap.ker_eq_bot.mpr Subtype.val_injective
  obtain ⟨π, hπ⟩ := i.exists_leftInverse_of_injective hi
  have hleft : (TensorProduct.map π π).comp (TensorProduct.map i i) = LinearMap.id := by
    rw [← TensorProduct.map_comp, hπ, TensorProduct.map_id]
  exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hleft z

private lemma trdeg_fractionRing_tensorProduct_lt_three {L E : Type u} [Field L] [IsAlgClosed L]
    [Field E] [Algebra L E] (hFE : IsFunctionField L E) :
    let _ : Algebra.IsRegularExtension L E := Algebra.IsRegularExtension.of_isAlgClosed
    let _ : IsDomain (E ⊗[L] E) := Algebra.IsRegularExtension.isDomain_tensorProduct E
    Algebra.trdeg L (FractionRing (E ⊗[L] E)) < (3 : Cardinal.{u}) := by
  let _ : Algebra.IsRegularExtension L E := Algebra.IsRegularExtension.of_isAlgClosed
  let _ : IsDomain (E ⊗[L] E) := Algebra.IsRegularExtension.isDomain_tensorProduct E
  let A₂ := E ⊗[L] E
  let ℰ₂ := FractionRing A₂
  have _ : FaithfulSMul E A₂ :=
    (faithfulSMul_iff_algebraMap_injective E A₂).mpr (algebraMap E A₂).injective
  have _ : FaithfulSMul A₂ ℰ₂ :=
    (faithfulSMul_iff_algebraMap_injective A₂ ℰ₂).mpr (IsFractionRing.injective A₂ ℰ₂)
  have _ : IsScalarTower L E ℰ₂ := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply L A₂ ℰ₂, IsScalarTower.algebraMap_apply L E A₂,
      ← IsScalarTower.algebraMap_apply E A₂ ℰ₂]
  have _ : FaithfulSMul E ℰ₂ :=
    (faithfulSMul_iff_algebraMap_injective E ℰ₂).mpr (algebraMap E ℰ₂).injective
  obtain ⟨x, hx⟩ := hFE.exists_transcendental
  let _ : FiniteDimensional L⟮x⟯ E := hFE.finiteDimensional_adjoin hx
  let φ₂ : E →ₐ[L] ℰ₂ := (IsScalarTower.toAlgHom L A₂ ℰ₂).comp Algebra.TensorProduct.includeRight
  let y : ℰ₂ := φ₂ x
  let K_y : IntermediateField E ℰ₂ := E⟮y⟯
  have htr_Ky : Algebra.trdeg E K_y ≤ 1 := by
    by_cases hy : Transcendental E y
    · exact le_of_eq hy.trdeg_adjoin_eq_one
    · have halg_y : IsAlgebraic E y := not_not.mp hy
      let _ : FiniteDimensional E K_y :=
        IntermediateField.adjoin.finiteDimensional halg_y.isIntegral
      rw [trdeg_eq_zero_iff.mpr (Algebra.IsAlgebraic.of_finite E K_y)]
      exact zero_le
  have hx_map : ∀ u ∈ L⟮x⟯, φ₂ u ∈ K_y := by
    have hle : L⟮x⟯.map φ₂ ≤ K_y.restrictScalars L := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
        Set.singleton_subset_iff]
      exact IntermediateField.mem_adjoin_simple_self E y
    exact fun u hu ↦ hle ⟨u, hu, rfl⟩
  let ψ : L⟮x⟯ →+* K_y :=
    { toFun := fun u ↦ ⟨φ₂ u.val, hx_map u.val u.property⟩
      map_one' := Subtype.ext φ₂.map_one
      map_mul' := fun a b ↦ Subtype.ext (φ₂.map_mul a.val b.val)
      map_zero' := Subtype.ext φ₂.map_zero
      map_add' := fun a b ↦ Subtype.ext (φ₂.map_add a.val b.val) }
  have hint_φ₂ : ∀ z : E, IsIntegral K_y (φ₂ z) := fun z ↦ by
    let p := minpoly L⟮x⟯ z
    refine ⟨p.map ψ, (minpoly.monic (Algebra.IsIntegral.isIntegral z)).map ψ, ?_⟩
    rw [Polynomial.eval₂_map,
      show (algebraMap K_y ℰ₂).comp ψ = φ₂.toRingHom.comp (algebraMap L⟮x⟯ E) from rfl,
      show φ₂ z = φ₂.toRingHom z from rfl, ← Polynomial.hom_eval₂]
    exact (congrArg φ₂ (minpoly.aeval L⟮x⟯ z)).trans φ₂.map_zero
  let K_all : IntermediateField K_y ℰ₂ := IntermediateField.adjoin K_y (Set.range φ₂)
  have halg_Kall : Algebra.IsAlgebraic K_y K_all :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨z, hz⟩ ↦ hz ▸ hint_φ₂ z
  have hA₂_mem : ∀ a : A₂, algebraMap A₂ ℰ₂ a ∈ K_all := fun a ↦ by
    refine TensorProduct.inductionOn a (fun e₁ e₂ ↦ ?_) (fun w₁ w₂ hw₁ hw₂ ↦ ?_)
    · have hprod : algebraMap A₂ ℰ₂ (e₁ ⊗ₜ[L] e₂) = algebraMap E ℰ₂ e₁ * φ₂ e₂ := by
        have htmul : (e₁ ⊗ₜ[L] e₂ : A₂) = algebraMap E A₂ e₁ * (1 ⊗ₜ[L] e₂) := by
          change e₁ ⊗ₜ[L] e₂ = (e₁ ⊗ₜ[L] 1) * (1 ⊗ₜ[L] e₂)
          simp
        rw [htmul, map_mul, ← IsScalarTower.algebraMap_apply E A₂ ℰ₂]
        rfl
      rw [hprod]
      have he₁_mem : algebraMap E ℰ₂ e₁ ∈ K_all :=
        K_all.algebraMap_mem (algebraMap E K_y e₁)
      have he₂_mem : φ₂ e₂ ∈ K_all :=
        IntermediateField.subset_adjoin K_y (Set.range φ₂) ⟨e₂, rfl⟩
      exact K_all.mul_mem he₁_mem he₂_mem
    · rw [map_add]
      exact K_all.add_mem hw₁ hw₂
  have hKall_top : K_all = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨num, den, _, rfl⟩ := IsFractionRing.div_surjective (A := A₂) w
    exact K_all.div_mem (hA₂_mem num) (hA₂_mem den)
  have halg_top : Algebra.IsAlgebraic K_y ℰ₂ := by
    rw [hKall_top] at halg_Kall
    exact IntermediateField.topEquiv.isAlgebraic_iff.mp halg_Kall
  have htr_top : Algebra.trdeg K_y ℰ₂ = 0 := trdeg_eq_zero_iff.mpr halg_top
  have _ : FaithfulSMul E K_y :=
    (faithfulSMul_iff_algebraMap_injective E K_y).mpr (algebraMap E K_y).injective
  have _ : FaithfulSMul K_y ℰ₂ :=
    (faithfulSMul_iff_algebraMap_injective K_y ℰ₂).mpr K_y.val.injective
  have hadd1 := trdeg_add_eq (A := ℰ₂) E K_y
  have hadd2 := trdeg_add_eq (A := ℰ₂) L E
  calc Algebra.trdeg L ℰ₂
      = Algebra.trdeg L E + Algebra.trdeg E ℰ₂ := hadd2.symm
    _ = 1 + (Algebra.trdeg E K_y + Algebra.trdeg K_y ℰ₂) := by
        rw [hFE.trdeg_eq_one, ← hadd1]
    _ = 1 + Algebra.trdeg E K_y := by rw [htr_top, add_zero]
    _ ≤ 1 + 1 := add_le_add_right htr_Ky 1
    _ = (2 : Cardinal.{u}) := by norm_num
    _ < (3 : Cardinal.{u}) := by norm_num

private noncomputable def placeEvalAlgHom {L E : Type u} [Field L] [IsAlgClosed L] [Field E]
    [Algebra L E] (hFE : IsFunctionField L E) (Q : Place L E) : Q.integers →ₐ[L] L :=
  (Q.residueFieldEquivOfDegreeEqOne
    (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom L Q.integers Q.ResidueField)

private lemma placeEvalAlgHom_eq_zero_iff {L E : Type u} [Field L] [IsAlgClosed L] [Field E]
    [Algebra L E] (hFE : IsFunctionField L E) (Q : Place L E) (z : Q.integers) :
    placeEvalAlgHom hFE Q z = 0 ↔ (z : E) ∈ Q.filtration 1 := by
  dsimp [placeEvalAlgHom]
  rw [map_eq_zero_iff _ (AlgEquiv.injective _), Q.residue_eq_zero_iff_valuation_lt_one,
    Q.mem_filtration_one_iff]

private lemma sub_algebraMap_placeEvalAlgHom_mem_filtration_one
    {L E : Type u} [Field L] [IsAlgClosed L] [Field E] [Algebra L E]
    (hFE : IsFunctionField L E) (Q : Place L E) (z : Q.integers) :
    (z : E) - algebraMap L E (placeEvalAlgHom hFE Q z) ∈ Q.filtration 1 := by
  let α := placeEvalAlgHom hFE Q z
  have hz_sub : placeEvalAlgHom hFE Q (z - algebraMap L Q.integers α) = 0 := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hmem := (placeEvalAlgHom_eq_zero_iff hFE Q (z - algebraMap L Q.integers α)).mp hz_sub
  simpa [Place.coe_algebraMap_constants] using hmem

private lemma placeEvalAlgHom_eq_iff_sub_mem_filtration_one
    {L E : Type u} [Field L] [IsAlgClosed L] [Field E] [Algebra L E]
    (hFE : IsFunctionField L E) (Q : Place L E) (z : Q.integers) (α : L) :
    placeEvalAlgHom hFE Q z = α ↔ (z : E) - algebraMap L E α ∈ Q.filtration 1 := by
  rw [← sub_eq_zero,
    show placeEvalAlgHom hFE Q z - α = placeEvalAlgHom hFE Q (z - algebraMap L Q.integers α) by
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply],
    placeEvalAlgHom_eq_zero_iff]
  simp [Place.coe_algebraMap_constants]

private lemma mem_filtration_two_iff_deriv
    {L E : Type u} [Field L] [CharZero L] [Field E] [Algebra L E]
    (hFE : IsFunctionField L E) {x : E} (hx : Transcendental L x) [Algebra.IsSeparable L⟮x⟯ E]
    {Q : Place L E} {a : L} (hord_u : Q.ord (x - algebraMap L E a) = 1)
    {z : E} (α : L) :
    z - algebraMap L E α ∈ Q.filtration 2 ↔
      z - algebraMap L E α ∈ Q.filtration 1 ∧
        derivativeOfSeparating hx z ∈ Q.filtration 1 := by
  let _ : CharZero L⟮x⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮x⟯).injective
  let _ : Algebra.IsSeparable L Q.ResidueField := Q.isSeparable_residueField_of_perfectField hFE
  set u := x - algebraMap L E a
  have hu_tr : Transcendental L u := Q.transcendental_of_ord_ne_zero (by omega)
  let _ : FiniteDimensional L⟮u⟯ E := hFE.finiteDimensional_adjoin hu_tr
  let _ : CharZero L⟮u⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮u⟯).injective
  have hDu_eq : ∀ w : E, derivativeOfSeparating hu_tr w = derivativeOfSeparating hx w :=
    derivativeOfSeparating_sub_algebraMap hx hu_tr
  set z' := z - algebraMap L E α
  have hDz' : derivativeOfSeparating hu_tr z' = derivativeOfSeparating hx z := by
    rw [hDu_eq, map_sub, Derivation.map_algebraMap, sub_zero]
  constructor
  · intro hz2
    refine ⟨Q.filtration_antitone (by omega) hz2, ?_⟩
    rw [← hDz']
    simpa using Q.derivativeOfSeparating_mem_filtration hord_u hu_tr hz2
  · rintro ⟨hz1, hDz1⟩
    by_contra hz2
    have hz'0 : z' ≠ 0 := fun h0 ↦ hz2 (h0 ▸ (Q.filtration 2).zero_mem)
    have hord_z' : Q.ord z' = 1 := by
      have hge1 := (Q.mem_filtration_iff_le_ord hz'0).mp hz1
      have hlt2 : ¬ (2 ≤ Q.ord z') := fun hge2 ↦ hz2 ((Q.mem_filtration_iff_le_ord hz'0).mpr hge2)
      omega
    have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hord_u
    have hlead := Q.derivativeOfSeparating_sub_zsmul_mem_filtration hord_u hu_tr hz1
    rw [one_smul, hDz'] at hlead
    have hquot_mem : u⁻¹ * z' ∈ Q.filtration 1 := by
      have := (Q.filtration 1).sub_mem hDz1 hlead
      simpa using this
    have hquot_ne0 : u⁻¹ * z' ≠ 0 := mul_ne_zero (inv_ne_zero hu0) hz'0
    have hord_quot := (Q.mem_filtration_iff_le_ord hquot_ne0).mp hquot_mem
    rw [Q.ord_mul (inv_ne_zero hu0) hz'0, Q.ord_inv, hord_u, hord_z'] at hord_quot
    omega

private lemma mem_filtration_three_iff_deriv2
    {L E : Type u} [Field L] [CharZero L] [Field E] [Algebra L E]
    (hFE : IsFunctionField L E) {x : E} (hx : Transcendental L x) [Algebra.IsSeparable L⟮x⟯ E]
    {Q : Place L E} {a : L} (hord_u : Q.ord (x - algebraMap L E a) = 1)
    {z : E} (α : L) :
    z - algebraMap L E α ∈ Q.filtration 3 ↔
      z - algebraMap L E α ∈ Q.filtration 1 ∧
        derivativeOfSeparating hx z ∈ Q.filtration 1 ∧
        derivativeOfSeparating hx (derivativeOfSeparating hx z) ∈ Q.filtration 1 := by
  let _ : CharZero L⟮x⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮x⟯).injective
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  let _ : Algebra.IsSeparable L Q.ResidueField := Q.isSeparable_residueField_of_perfectField hFE
  set u := x - algebraMap L E a
  have hu_tr : Transcendental L u := Q.transcendental_of_ord_ne_zero (by omega)
  let _ : FiniteDimensional L⟮u⟯ E := hFE.finiteDimensional_adjoin hu_tr
  let _ : CharZero L⟮u⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮u⟯).injective
  have hDu_eq : ∀ w : E, derivativeOfSeparating hu_tr w = derivativeOfSeparating hx w :=
    derivativeOfSeparating_sub_algebraMap hx hu_tr
  set z' := z - algebraMap L E α
  have hDz' : derivativeOfSeparating hu_tr z' = derivativeOfSeparating hx z := by
    rw [hDu_eq, map_sub, Derivation.map_algebraMap, sub_zero]
  have hD2z' : derivativeOfSeparating hu_tr (derivativeOfSeparating hu_tr z') =
      derivativeOfSeparating hx (derivativeOfSeparating hx z) := by
    rw [hDz', hDu_eq]
  constructor
  · intro hz3
    have hDz2 : derivativeOfSeparating hu_tr z' ∈ Q.filtration 2 := by
      simpa using Q.derivativeOfSeparating_mem_filtration hord_u hu_tr hz3
    have hD2z1 : derivativeOfSeparating hu_tr (derivativeOfSeparating hu_tr z') ∈
        Q.filtration 1 := by
      simpa using Q.derivativeOfSeparating_mem_filtration hord_u hu_tr hDz2
    refine ⟨Q.filtration_antitone (by omega) hz3, ?_, ?_⟩
    · rw [← hDz']; exact Q.filtration_antitone (by omega) hDz2
    · rwa [← hD2z']
  · rintro ⟨hz1, hDz1, hD2z1⟩
    have hz2 : z' ∈ Q.filtration 2 :=
      (mem_filtration_two_iff_deriv hFE hx hord_u α).mpr ⟨hz1, hDz1⟩
    by_contra hz3
    have hz'0 : z' ≠ 0 := fun h0 ↦ hz3 (h0 ▸ (Q.filtration 3).zero_mem)
    have hord_z' : Q.ord z' = 2 := by
      have hge2 := (Q.mem_filtration_iff_le_ord hz'0).mp hz2
      have hlt3 : ¬ (3 ≤ Q.ord z') := fun hge3 ↦ hz3 ((Q.mem_filtration_iff_le_ord hz'0).mpr hge3)
      omega
    have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hord_u
    have hiter := Q.iterate_derivativeOfSeparating_sub_zsmul_mem_filtration hord_u hu_tr hz2 2
    have hdesc2 : (descPochhammer ℤ 2).eval (2 : ℤ) = 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_eval,
        show (1 : ℕ) = 0 + 1 from rfl, descPochhammer_succ_eval, descPochhammer_zero,
        Polynomial.eval_one]
      norm_num
    rw [Function.iterate_succ_apply', Function.iterate_one, hD2z', hdesc2] at hiter
    have hiter1 : derivativeOfSeparating hx (derivativeOfSeparating hx z) -
        (2 : ℤ) • (u⁻¹ ^ 2 * z') ∈ Q.filtration 1 := by
      simpa using hiter
    have h2mem : (2 : L) • (u⁻¹ ^ 2 * z') ∈ Q.filtration 1 := by
      have hsub := (Q.filtration 1).sub_mem hD2z1 hiter1
      have heq : derivativeOfSeparating hx (derivativeOfSeparating hx z) -
          (derivativeOfSeparating hx (derivativeOfSeparating hx z) -
            (2 : ℤ) • (u⁻¹ ^ 2 * z')) = (2 : L) • (u⁻¹ ^ 2 * z') := by
        rw [sub_sub_cancel, zsmul_eq_mul, Int.cast_two, Algebra.smul_def, map_ofNat]
      rwa [heq] at hsub
    have h2ne : (2 : L) ≠ 0 := two_ne_zero
    have hmem1 : u⁻¹ ^ 2 * z' ∈ Q.filtration 1 := by
      simpa [inv_smul_smul₀ h2ne] using (Q.filtration 1).smul_mem (2 : L)⁻¹ h2mem
    have hq_ne0 : u⁻¹ ^ 2 * z' ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hu0)) hz'0
    have hord_q := (Q.mem_filtration_iff_le_ord hq_ne0).mp hmem1
    rw [Q.ord_mul (pow_ne_zero 2 (inv_ne_zero hu0)) hz'0, Q.ord_pow, Q.ord_inv, hord_u,
      hord_z'] at hord_q
    omega

private lemma ramification_of_simple_poles
    {L E : Type u} [Field L] [IsAlgClosed L] [Field E] [Algebra L E]
    (hFE : IsFunctionField L E) {D_L : Divisor L E}
    (hD_red : ∀ Q ∈ D_L.support, D_L.coeff Q = 1)
    {t : E} (ht : Transcendental L t)
    (htD : t ∈ riemannRochSpace D_L)
    (ht_poles : ∀ Q ∈ D_L.support, t ∉ riemannRochSpace (D_L - WeilDivisor.ofPoint Q)) :
    let _ := ratFuncAlgebraOfTranscendental ht
    let _ := isScalarTower_ratFuncAlgebraOfTranscendental ht
    let _ := isFunctionField_iff_functionField.mp hFE
    (∀ Q ∈ D_L.support,
      Q.restrict L (RatFunc L) = Place.infty L ∧ Q.ramificationIdx (RatFunc L) = 1) ∧
    (∀ Q : Place L E, Q ∉ D_L.support →
      ∃ htQ : t ∈ Q.integers,
        Q.restrict L (RatFunc L) =
          Place.adicOfIrreducible
            (Polynomial.irreducible_X_sub_C (placeEvalAlgHom hFE Q ⟨t, htQ⟩)) ∧
        Q.ord (t - algebraMap L E (placeEvalAlgHom hFE Q ⟨t, htQ⟩)) =
          (Q.ramificationIdx (RatFunc L) : ℤ)) := by
  let _ := ratFuncAlgebraOfTranscendental ht
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental ht
  let _ := isFunctionField_iff_functionField.mp hFE
  have hX : algebraMap (RatFunc L) E RatFunc.X = t :=
    algebraMap_ratFuncAlgebraOfTranscendental_X ht
  have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ isAlgebraic_zero)
  refine ⟨fun Q hQ ↦ ?_, fun Q hQ ↦ ?_⟩
  · have hord_neg1 : Q.ord t = -1 := by
      have h := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint htD (ht_poles Q hQ)
      rwa [hD_red Q hQ] at h
    set P₀ := Q.restrict L (RatFunc L)
    have hdeg_P₀ : P₀.degree = 1 :=
      P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField (IsFunctionField.ratFunc L)
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg_P₀ with hinf | ⟨a, ha⟩
    · refine ⟨hinf, ?_⟩
      have hord_rel := Place.ord_algebraMap_restrict L (RatFunc L) Q RatFunc.X
      rw [hX, hord_neg1, show Q.restrict L (RatFunc L) = P₀ from rfl, hinf,
        Place.ord_infty, RatFunc.intDegree_X] at hord_rel
      omega
    · exfalso
      have hord_rel := Place.ord_algebraMap_restrict L (RatFunc L) Q RatFunc.X
      rw [hX, hord_neg1, show Q.restrict L (RatFunc L) = P₀ from rfl, ha] at hord_rel
      have hnonneg : 0 ≤ (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).ord
          (RatFunc.X : RatFunc L) := by
        rw [← RatFunc.algebraMap_X, Place.ord_adicOfIrreducible_algebraMap]
        exact Int.natCast_nonneg _
      have he_pos : (0 : ℤ) < Q.ramificationIdx (RatFunc L) := by
        exact_mod_cast Place.ramificationIdx_pos (RatFunc L) Q
      nlinarith
  · have hcoeff0 : D_L.coeff Q = 0 := by
      simpa only [WeilDivisor.mem_support_iff, not_not] using hQ
    have hord_nonneg : 0 ≤ Q.ord t := by
      have h := (mem_riemannRochSpace_iff_neg_le_ord ht0).mp htD Q
      rwa [hcoeff0, neg_zero] at h
    have htQ : t ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr hord_nonneg
    refine ⟨htQ, ?_⟩
    set α := placeEvalAlgHom hFE Q ⟨t, htQ⟩
    set P₀ := Q.restrict L (RatFunc L)
    have hdeg_P₀ : P₀.degree = 1 :=
      P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField (IsFunctionField.ratFunc L)
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg_P₀ with hinf | ⟨a, ha⟩
    · exfalso
      have hord_rel := Place.ord_algebraMap_restrict L (RatFunc L) Q RatFunc.X
      rw [hX, show Q.restrict L (RatFunc L) = P₀ from rfl, hinf, Place.ord_infty,
        RatFunc.intDegree_X] at hord_rel
      have he_pos : (0 : ℤ) < Q.ramificationIdx (RatFunc L) := by
        exact_mod_cast Place.ramificationIdx_pos (RatFunc L) Q
      omega
    · have hord_sub_a : Q.ord (t - algebraMap L E a) = (Q.ramificationIdx (RatFunc L) : ℤ) := by
        have hrel := Place.ord_algebraMap_restrict L (RatFunc L) Q (RatFunc.X - RatFunc.C a)
        have hmap_sub : algebraMap (RatFunc L) E (RatFunc.X - RatFunc.C a) =
            t - algebraMap L E a := by
          rw [map_sub, hX, ← RatFunc.algebraMap_eq_C,
            ← IsScalarTower.algebraMap_apply L (RatFunc L) E]
        rw [hmap_sub, show Q.restrict L (RatFunc L) = P₀ from rfl, ha,
          Place.ord_adicOfIrreducible_X_sub_C_self, mul_one] at hrel
        exact hrel
      have he_pos : (1 : ℤ) ≤ Q.ramificationIdx (RatFunc L) := by
        exact_mod_cast Place.ramificationIdx_pos (RatFunc L) Q
      have hsub_ne0 : t - algebraMap L E a ≠ 0 := fun h0 ↦ by
        rw [h0, Place.ord_zero] at hord_sub_a
        omega
      have hmem1 : t - algebraMap L E a ∈ Q.filtration 1 :=
        (Q.mem_filtration_iff_le_ord hsub_ne0).mpr (hord_sub_a ▸ he_pos)
      have ha_eq : α = a :=
        (placeEvalAlgHom_eq_iff_sub_mem_filtration_one hFE Q ⟨t, htQ⟩ a).mpr hmem1
      subst ha_eq
      exact ⟨ha, hord_sub_a⟩

/-- **Existence of a Morse Separating Element**: over a characteristic-zero field `K`, let `F / K`
be a function field with exact constant field `K`, let `L / K` be an algebraically closed algebraic
extension, and let `E = F · L` (`constantCompositum F L E = ⊤`). Then there exists an element
`t ∈ F` transcendental over `K` such that `t` remains transcendental over `L` in `E`, and for the
induced `L`-algebra embedding `RatFunc L →ₐ[L] E` sending `RatFunc.X ↦ t`, every place of `E / L`
has ramification index at most `2` over `RatFunc L` and at most one place in each fiber over
`Place L (RatFunc L)` has ramification index strictly greater than `1`. -/
public theorem exists_morse_element
    {K F L E : Type u} [Field K] [CharZero K] [Field F] [Algebra K F]
    [Field L] [IsAlgClosed L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [Field E] [Algebra K E] [Algebra L E] [Algebra F E]
    [IsScalarTower K L E] [IsScalarTower K F E]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hcomp : constantCompositum F L E = ⊤) :
    ∃ t : F, Transcendental K t ∧ Transcendental L (algebraMap F E t) ∧
      ∃ (_ : Algebra (RatFunc L) E) (_ : IsScalarTower L (RatFunc L) E)
        (_ : FiniteDimensional (RatFunc L) E),
        algebraMap (RatFunc L) E RatFunc.X = algebraMap F E t ∧
        ∀ P₀ : Place L (RatFunc L),
          (∀ Q : Place L E, Q.restrict L (RatFunc L) = P₀ → Q.ramificationIdx (RatFunc L) ≤ 2) ∧
          (∀ Q₁ Q₂ : Place L E,
            Q₁.restrict L (RatFunc L) = P₀ → Q₂.restrict L (RatFunc L) = P₀ →
            1 < Q₁.ramificationIdx (RatFunc L) → 1 < Q₂.ramificationIdx (RatFunc L) →
            Q₁ = Q₂) := by
  classical
  let _ : Algebra.IsAlgebraic F E := isAlgebraic_of_constantCompositum_eq_top (k := K) hcomp
  let _ : ∀ P : Place K F, Finite {P' : Place L E // P'.restrict K F = P} :=
    fun P ↦ Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hFE : IsFunctionField L E := hF.of_constantCompositum_eq_top hcomp
  have _ : Algebra.IsRegularExtension L E := Algebra.IsRegularExtension.of_isAlgClosed
  have hexE : IsIntegrallyClosedIn L E := Algebra.IsRegularExtension.isIntegrallyClosedIn
  obtain ⟨c₀, hc₀⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hFE hexE
  let N_pts : ℕ := max c₀.toNat (genus L E) + 10
  have _ : Infinite (Place K F) := Place.infinite hF
  obtain ⟨S_pts, -, hcard_pts⟩ :=
    (Set.infinite_univ (α := Place K F)).exists_subset_card_eq N_pts
  let D : Divisor K F := WeilDivisor.ofFinset S_pts
  let D_L : Divisor L E := Divisor.conorm L E D
  have hD_L_coeff : ∀ Q : Place L E,
      D_L.coeff Q = if Q.restrict K F ∈ S_pts then 1 else 0 := fun Q ↦ by
    rw [Divisor.coeff_conorm,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := K) hcomp Q,
      Nat.cast_one, one_mul, WeilDivisor.coeff_ofFinset]
  have hD_L_nonneg : 0 ≤ D_L := WeilDivisor.le_iff.mpr fun Q ↦ by
    rw [WeilDivisor.coeff_zero, hD_L_coeff]
    split_ifs <;> omega
  have hD_L_red : ∀ Q ∈ D_L.support, D_L.coeff Q = 1 := fun Q hQ ↦ by
    have hne := WeilDivisor.mem_support_iff.mp hQ
    rw [hD_L_coeff] at hne ⊢
    split_ifs at hne ⊢ <;> omega
  have hcard_DL : N_pts ≤ D_L.support.card := by
    let resFn : Place L E → Place K F := fun Q ↦ Q.restrict K F
    have hsub : S_pts ⊆ D_L.support.image resFn := fun P hP ↦ by
      obtain ⟨Q, hQ⟩ := Place.restrict_surjective (k := K) (F := F) hFE P
      refine Finset.mem_image.mpr ⟨Q, WeilDivisor.mem_support_iff.mpr ?_, hQ⟩
      have hQ' : Q.restrict K F = P := hQ
      rw [hD_L_coeff, hQ', ite_eq_left_iff.mpr fun h' ↦ absurd hP h']
      exact one_ne_zero
    calc N_pts = S_pts.card := hcard_pts.symm
      _ ≤ (D_L.support.image resFn).card := Finset.card_le_card hsub
      _ ≤ D_L.support.card := Finset.card_image_le
  have hdeg_DL : Divisor.degree D_L = (D_L.support.card : ℤ) := by
    rw [Divisor.degree_eq_sum_support]
    have hsum : ∑ Q ∈ D_L.support, D_L Q * (Q.degree : ℤ) = ∑ _ ∈ D_L.support, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have h1 : D_L Q = 1 := hD_L_red Q hQ
      have h2 : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
      rw [h1, h2]
      norm_num
    rw [hsum, Finset.sum_const, nsmul_one]
  have hN_ge : c₀ + 10 ≤ Divisor.degree D_L ∧ (genus L E : ℤ) + 10 ≤ Divisor.degree D_L := by
    rw [hdeg_DL]
    have h1 : (N_pts : ℤ) ≤ D_L.support.card := by exact_mod_cast hcard_DL
    have h2 : c₀ ≤ max c₀.toNat (genus L E) := by omega
    have h3 : (genus L E : ℤ) ≤ max c₀.toNat (genus L E) := by omega
    dsimp [N_pts] at h1
    omega
  let _ : FiniteDimensional K (riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
  let V := riemannRochSpace D_L
  let _ : FiniteDimensional L V := finiteDimensional_riemannRochSpace hFE D_L
  let q : ℕ := Module.finrank K (riemannRochSpace D)
  have hq_dim : D_L.dim = q := by
    rw [Divisor.dim_conorm hex hcomp hF D, Divisor.dim_def]
  have hq_eq : (q : ℤ) = Divisor.degree D_L + 1 - genus L E := by
    rw [← hq_dim]
    exact hc₀ D_L (by omega)
  have hq_ge : 11 ≤ q := by omega
  let bF : Module.Basis (Fin q) K (riemannRochSpace D) := Module.finBasis K (riemannRochSpace D)
  let bCon : Module.Basis (Fin q) L V := riemannRochSpaceConormBasis hex hcomp hF D bF
  let eV : (Fin q → L) ≃ₗ[L] V := bCon.equivFun.symm
  let bE : Fin q → E := fun j ↦ algebraMap F E (bF j)
  have heV_coe : ∀ c : Fin q → L, ((eV c : V) : E) = ∑ j : Fin q, c j • bE j := fun c ↦ by
    dsimp [eV, bE]
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul, riemannRochSpaceConormBasis_apply]
  let v1_V : V := ⟨1, one_mem_riemannRochSpace_iff.mpr hD_L_nonneg⟩
  have hv1_ne0 : v1_V ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Subtype.val h0)
  let L1_V : Submodule L V := Submodule.span L {v1_V}
  have hfr_L1 : Module.finrank L L1_V = 1 := finrank_span_singleton hv1_ne0
  let R_V (D' : Divisor L E) : Submodule L V := (riemannRochSpace D').comap V.subtype
  have hfr_RV : ∀ {D' : Divisor L E}, D' ≤ D_L → Module.finrank L (R_V D') = D'.dim := by
    intro D' hle
    let _ : FiniteDimensional L (riemannRochSpace D') := finiteDimensional_riemannRochSpace hFE D'
    let eqv : R_V D' ≃ₗ[L] riemannRochSpace D' :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.val, riemannRochSpace_mono hle y.property⟩, y.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [eqv.finrank_eq, Divisor.dim_def]
  have hfr_comap_eV : ∀ U : Submodule L V,
      Module.finrank L (U.comap eV.toLinearMap) = Module.finrank L U := fun U ↦ by
    let eqv : U.comap eV.toLinearMap ≃ₗ[L] U :=
      { toFun := fun x ↦ ⟨eV x.val, x.property⟩
        map_add' := fun a b ↦ Subtype.ext (eV.map_add a.val b.val)
        map_smul' := fun r a ↦ Subtype.ext (eV.map_smul r a.val)
        invFun := fun y ↦ ⟨eV.symm y.val, by simp [y.property]⟩
        left_inv := fun x ↦ Subtype.ext (eV.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eV.apply_symm_apply y.val) }
    exact eqv.finrank_eq
  have hfr_L1_RV_le : ∀ {D' : Divisor L E}, D' ≤ D_L →
      Module.finrank L ((L1_V ⊔ R_V D').comap eV.toLinearMap) ≤ 1 + D'.dim := by
    intro D' hle
    rw [hfr_comap_eV]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L1_V (R_V D')
    rw [hfr_L1, hfr_RV hle] at hsup
    omega
  have hmem_L1_RV : ∀ {D' : Divisor L E} {c : Fin q → L} (α : L),
      (eV c : E) - algebraMap L E α ∈ riemannRochSpace D' →
      c ∈ (L1_V ⊔ R_V D').comap eV.toLinearMap := by
    intro D' c α hmem
    change eV c ∈ L1_V ⊔ R_V D'
    have hα_mem : α • v1_V ∈ L1_V := Submodule.smul_mem _ α (Submodule.subset_span rfl)
    have hdiff_V : eV c - α • v1_V ∈ R_V D' := by
      change ((eV c - α • v1_V : V) : E) ∈ riemannRochSpace D'
      have hcoe_eq : ((eV c - α • v1_V : V) : E) = (eV c : E) - algebraMap L E α := by
        rw [Submodule.coe_sub, Submodule.coe_smul, Algebra.algebraMap_eq_smul_one]
      rwa [hcoe_eq]
    have heq : eV c = α • v1_V + (eV c - α • v1_V) := by abel
    rw [heq]
    exact Submodule.add_mem_sup hα_mem hdiff_V
  obtain ⟨x, hx⟩ := hFE.exists_transcendental
  let _ : FiniteDimensional L⟮x⟯ E := hFE.finiteDimensional_adjoin hx
  let _ : CharZero L⟮x⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮x⟯).injective
  let f₀ : Fin q → E := bE
  let f₁ : Fin q → E := fun j ↦ derivativeOfSeparating hx (f₀ j)
  let f₂ : Fin q → E := fun j ↦ derivativeOfSeparating hx (f₁ j)
  let G_fin : Finset E :=
    Finset.univ.image f₀ ∪ Finset.univ.image f₁ ∪ Finset.univ.image f₂
  let R₁ : Subalgebra L E := Algebra.adjoin L (G_fin : Set E)
  have hcoe_sum : ∀ s : Fin q → R₁,
      ((∑ j : Fin q, s j : R₁) : E) = ∑ j : Fin q, (s j : E) :=
    fun s ↦ map_sum R₁.val s Finset.univ
  let g₀ : Fin q → R₁ := fun j ↦
    ⟨f₀ j, Algebra.subset_adjoin
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))⟩
  let g₁ : Fin q → R₁ := fun j ↦
    ⟨f₁ j, Algebra.subset_adjoin
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))⟩
  let g₂ : Fin q → R₁ := fun j ↦
    ⟨f₂ j, Algebra.subset_adjoin
      (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))))⟩
  let S_poles : Finset (Place L E) :=
    G_fin.biUnion fun z ↦ (Place.finite_setOf_ord_neg hFE z).toFinset
  let S_xpole : Finset (Place L E) := (Place.finite_setOf_ord_neg hFE x).toFinset
  let S_xram : Finset (Place L E) :=
    (Place.finite_setOf_forall_ord_sub_algebraMap_ne_one (x := x) hFE).toFinset
  let S_exc_init : Finset (Place L E) := D_L.support ∪ S_poles ∪ S_xpole ∪ S_xram
  have hR₁_int : ∀ {Q : Place L E}, Q ∉ S_exc_init → ∀ u ∈ R₁, u ∈ Q.integers := by
    intro Q hQ u hu
    have hG : ∀ z ∈ (G_fin : Set E), z ∈ Q.integers := by
      intro z hz
      have hnot_pole : Q ∉ S_poles := fun hp ↦
        hQ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp)))
      have hord : ¬ (Q.ord z < 0) := fun hlt ↦
        hnot_pole (Finset.mem_biUnion.mpr ⟨z, Finset.mem_coe.mp hz,
          (Place.finite_setOf_ord_neg hFE z).mem_toFinset.mpr hlt⟩)
      exact Q.mem_integers_iff_ord_nonneg.mpr (not_lt.mp hord)
    refine Algebra.adjoin_induction (fun z hz ↦ hG z hz) (fun c ↦ ?_)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hu
    have hc : (algebraMap L Q.integers c : E) = algebraMap L E c := Q.coe_algebraMap_constants c
    rw [← hc]
    exact (algebraMap L Q.integers c).property
  let evalAt : ∀ {Q : Place L E}, Q ∉ S_exc_init → R₁ →ₐ[L] L := fun {Q} hQ ↦
    (placeEvalAlgHom hFE Q).comp
      { toFun := fun u ↦ ⟨u.val, hR₁_int hQ u.val u.property⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun c ↦ Subtype.ext (Q.coe_algebraMap_constants c).symm }
  have hunif_x : ∀ {Q : Place L E}, Q ∉ S_exc_init → ∃ a : L, Q.ord (x - algebraMap L E a) = 1 := by
    intro Q hQ
    have hnot_xp : Q ∉ S_xpole := fun hp ↦
      hQ (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
    have hnot_xr : Q ∉ S_xram := fun hr ↦ hQ (Finset.mem_union_right _ hr)
    have hx_nonneg : 0 ≤ Q.ord x := not_lt.mp fun hlt ↦
      hnot_xp ((Place.finite_setOf_ord_neg hFE x).mem_toFinset.mpr hlt)
    have hdeg1 : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
    by_contra hall
    push Not at hall
    exact hnot_xr
      ((Place.finite_setOf_forall_ord_sub_algebraMap_ne_one (x := x) hFE).mem_toFinset.mpr
        ⟨hdeg1, hx_nonneg, hall⟩)
  let M₂ : Matrix (Fin 2) (Fin q) R₁ := fun i j ↦
    match i with
    | ⟨0, _⟩ => g₁ j
    | ⟨1, _⟩ => g₂ j
  have hsurj_M₂ : ∀ {Q : Place L E} (hQ : Q ∉ S_exc_init),
      Function.Surjective
        (fun c : Fin q → L ↦ fun i : Fin 2 ↦ ∑ j : Fin q, evalAt hQ (M₂ i j) * c j) := by
    intro Q hQ
    let J₂ : (Fin q → L) →ₗ[L] (Fin 2 → L) :=
      { toFun := fun c i ↦ ∑ j : Fin q, evalAt hQ (M₂ i j) * c j
        map_add' := fun c₁ c₂ ↦ by
          ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    have hQ_supp : Q ∉ D_L.support := fun hs ↦
      hQ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs)))
    let D' : Divisor L E := D_L - (3 : ℤ) • WeilDivisor.ofPoint Q
    have hD'_le : D' ≤ D_L := sub_le_self D_L
      (zsmul_nonneg (WeilDivisor.ofPoint_nonneg Q) (by decide : (0 : ℤ) ≤ 3))
    have hD'_deg : Divisor.degree D' = Divisor.degree D_L - 3 := by
      rw [Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint,
        Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE]
      ring
    have hD'_dim : D'.dim = q - 3 := by
      have hd := hc₀ D' (by omega)
      omega
    have hker_le : LinearMap.ker J₂ ≤ (L1_V ⊔ R_V D').comap eV.toLinearMap := by
      intro c hc
      have hc0 : J₂ c 0 = 0 := congrFun hc 0
      have hc1 : J₂ c 1 = 0 := congrFun hc 1
      let zR : R₁ := ∑ j : Fin q, c j • g₀ j
      have hz_eq : (zR : E) = (eV c : E) := by
        rw [heV_coe, hcoe_sum]
        refine Finset.sum_congr rfl fun j _ ↦ rfl
      let α : L := evalAt hQ zR
      have hz1 : (eV c : E) - algebraMap L E α ∈ Q.filtration 1 := by
        rw [← hz_eq]
        exact sub_algebraMap_placeEvalAlgHom_mem_filtration_one hFE Q ⟨zR.val, hR₁_int hQ zR.val
            zR.property⟩
      have hDz_eq : derivativeOfSeparating hx (eV c : E) =
          ((∑ j : Fin q, c j • g₁ j : R₁) : E) := by
        rw [heV_coe, map_sum, hcoe_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Derivation.map_smul _ (c j) (bE j)
      have hD2z_eq : derivativeOfSeparating hx (derivativeOfSeparating hx (eV c : E)) =
          ((∑ j : Fin q, c j • g₂ j : R₁) : E) := by
        rw [hDz_eq, hcoe_sum, map_sum, hcoe_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Derivation.map_smul _ (c j) (f₁ j)
      have hDz1 : derivativeOfSeparating hx (eV c : E) ∈ Q.filtration 1 := by
        rw [hDz_eq]
        refine (placeEvalAlgHom_eq_zero_iff hFE Q
          ⟨_, hR₁_int hQ _ (∑ j : Fin q, c j • g₁ j).property⟩).mp ?_
        change evalAt hQ (∑ j : Fin q, c j • g₁ j) = 0
        rw [map_sum]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hc0
        rw [AlgHom.map_smul_of_tower, smul_eq_mul, mul_comm]
      have hD2z1 :
          derivativeOfSeparating hx (derivativeOfSeparating hx (eV c : E)) ∈ Q.filtration 1 := by
        rw [hD2z_eq]
        refine (placeEvalAlgHom_eq_zero_iff hFE Q
          ⟨_, hR₁_int hQ _ (∑ j : Fin q, c j • g₂ j).property⟩).mp ?_
        change evalAt hQ (∑ j : Fin q, c j • g₂ j) = 0
        rw [map_sum]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hc1
        rw [AlgHom.map_smul_of_tower, smul_eq_mul, mul_comm]
      obtain ⟨a, ha⟩ := hunif_x hQ
      have hz3 : (eV c : E) - algebraMap L E α ∈ Q.filtration 3 :=
        (mem_filtration_three_iff_deriv2 hFE hx ha α).mpr ⟨hz1, hDz1, hD2z1⟩
      refine hmem_L1_RV α ?_
      by_cases hsub0 : (eV c : E) - algebraMap L E α = 0
      · rw [hsub0]; exact zero_mem _
      · rw [mem_riemannRochSpace_iff_neg_le_ord hsub0]
        intro P
        by_cases hPQ : P = Q
        · subst hPQ
          have hcoeffQ : D'.coeff P = -3 := by
            have h0 : D_L.coeff P = 0 := by
              simpa only [WeilDivisor.mem_support_iff, not_not] using hQ_supp
            simp [D', h0]
          rw [hcoeffQ, neg_neg]
          exact (P.mem_filtration_iff_le_ord hsub0).mp hz3
        · have hcoeffP : D'.coeff P = D_L.coeff P := by
            simp [D', WeilDivisor.coeff_ofPoint_of_ne hPQ]
          rw [hcoeffP]
          have hmem_DL : (eV c : E) - algebraMap L E α ∈ riemannRochSpace D_L := by
            have h1 : algebraMap L E α ∈ riemannRochSpace D_L := by
              rw [Algebra.algebraMap_eq_smul_one]
              exact Submodule.smul_mem _ α (one_mem_riemannRochSpace_iff.mpr hD_L_nonneg)
            exact (riemannRochSpace D_L).sub_mem (eV c).property h1
          exact (mem_riemannRochSpace_iff_neg_le_ord hsub0).mp hmem_DL P
    have hfr_ker : Module.finrank L (LinearMap.ker J₂) ≤ q - 2 := by
      have h1 := Submodule.finrank_mono hker_le
      have h2 := hfr_L1_RV_le hD'_le
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker J₂
    rw [Module.finrank_fin_fun L] at hrn
    have hfr_range : Module.finrank L (LinearMap.range J₂) = 2 := by
      have hle : Module.finrank L (LinearMap.range J₂) ≤ 2 := by
        simpa [Module.finrank_fin_fun L] using Submodule.finrank_le (LinearMap.range J₂)
      omega
    have htop : LinearMap.range J₂ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfr_range, Module.finrank_fin_fun L])
    exact LinearMap.range_eq_top.mp htop
  have _ : Infinite (Place L E) := Place.infinite hFE
  obtain ⟨Q_test, hQ_test_set⟩ := S_exc_init.finite_toSet.infinite_compl.nonempty
  have hQ_test : Q_test ∉ S_exc_init := fun hm ↦ hQ_test_set (Finset.mem_coe.mpr hm)
  obtain ⟨ι₂, hι₂_inj, hdet₂_eval⟩ :=
    exists_inj_det_ne_zero_fin2 (M₂.map (evalAt hQ_test)) (hsurj_M₂ hQ_test)
  let Δ₂ : R₁ := (M₂.submatrix id ι₂).det
  have hmap_det₂ : ∀ {Q : Place L E} (hQ : Q ∉ S_exc_init),
      evalAt hQ Δ₂ = ((M₂.map (evalAt hQ)).submatrix id ι₂).det := fun hQ ↦ by
    dsimp [Δ₂]
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    rfl
  have hΔ₂_ne0 : Δ₂ ≠ 0 := fun h0 ↦ hdet₂_eval (by rw [← hmap_det₂ hQ_test, h0, map_zero])
  have hΔ₂_E_ne0 : (Δ₂ : E) ≠ 0 := fun h0 ↦ hΔ₂_ne0 (Subtype.ext h0)
  let S_zeros_Δ₂ : Finset (Place L E) := (Place.finite_setOf_ord_pos hFE (Δ₂ : E)).toFinset
  let S_exc : Finset (Place L E) := S_exc_init ∪ S_zeros_Δ₂
  have heval_Δ₂_ne0 : ∀ {Q : Place L E} (hQ : Q ∉ S_exc),
      evalAt (fun hi ↦ hQ (Finset.mem_union_left _ hi)) Δ₂ ≠ 0 := by
    intro Q hQ h0
    have hQ_init : Q ∉ S_exc_init := fun hi ↦ hQ (Finset.mem_union_left _ hi)
    have hQ_z : Q ∉ S_zeros_Δ₂ := fun hz ↦ hQ (Finset.mem_union_right _ hz)
    have hmem1 : (Δ₂ : E) ∈ Q.filtration 1 :=
      (placeEvalAlgHom_eq_zero_iff hFE Q ⟨Δ₂.val, hR₁_int hQ_init Δ₂.val Δ₂.property⟩).mp h0
    have hord1 : 1 ≤ Q.ord (Δ₂ : E) := (Q.mem_filtration_iff_le_ord hΔ₂_E_ne0).mp hmem1
    exact hQ_z ((Place.finite_setOf_ord_pos hFE (Δ₂ : E)).mem_toFinset.mpr
      (show 0 < Q.ord (Δ₂ : E) by omega))
  obtain ⟨H₂, hH₂_ne0, hH₂_van⟩ :=
    MvPolynomial.exists_ne_zero_aeval_eq_zero_of_linear_system (L := L) (R := R₁) (ℰ := E)
      Subtype.val_injective (by rw [hFE.trdeg_eq_one]; norm_num) M₂ hι₂_inj hΔ₂_ne0
  let R₂ := R₁ ⊗[L] R₁
  let A₂ := E ⊗[L] E
  let ℰ₂ := FractionRing A₂
  let _ : IsDomain A₂ := Algebra.IsRegularExtension.isDomain_tensorProduct E
  let j_R₂ : R₂ →ₐ[L] ℰ₂ :=
    (IsScalarTower.toAlgHom L A₂ ℰ₂).comp (Algebra.TensorProduct.map R₁.val R₁.val)
  have hinj_R₂ : Function.Injective j_R₂ :=
    (IsFractionRing.injective A₂ ℰ₂).comp (injective_tensorProduct_map_subalgebra R₁)
  let algR₂_ℰ₂ : Algebra R₂ ℰ₂ := j_R₂.toRingHom.toAlgebra
  let _ : Algebra R₂ ℰ₂ := algR₂_ℰ₂
  have _ : IsScalarTower L R₂ ℰ₂ := .of_algebraMap_eq' j_R₂.comp_algebraMap.symm
  have htr_ℰ₂ : Algebra.trdeg L ℰ₂ < (3 : Cardinal.{u}) :=
    trdeg_fractionRing_tensorProduct_lt_three hFE
  let M₃ : Matrix (Fin 3) (Fin q) R₂ := fun i j ↦
    match i with
    | ⟨0, _⟩ => g₀ j ⊗ₜ[L] (1 : R₁) - (1 : R₁) ⊗ₜ[L] g₀ j
    | ⟨1, _⟩ => g₁ j ⊗ₜ[L] (1 : R₁)
    | ⟨2, _⟩ => (1 : R₁) ⊗ₜ[L] g₁ j
  let evalPair : ∀ {Q₁ Q₂ : Place L E}, Q₁ ∉ S_exc_init → Q₂ ∉ S_exc_init → R₂ →ₐ[L] L :=
    fun hQ₁ hQ₂ ↦ Algebra.TensorProduct.productMap (evalAt hQ₁) (evalAt hQ₂)
  have hevalPair_M₃_0 : ∀ {Q₁ Q₂ : Place L E} (hQ₁ : Q₁ ∉ S_exc_init) (hQ₂ : Q₂ ∉ S_exc_init)
      (j : Fin q),
      evalPair hQ₁ hQ₂ (M₃ 0 j) = evalAt hQ₁ (g₀ j) - evalAt hQ₂ (g₀ j) := fun hQ₁ hQ₂ j ↦ by
    change Algebra.TensorProduct.productMap (evalAt hQ₁) (evalAt hQ₂)
      (g₀ j ⊗ₜ[L] 1 - 1 ⊗ₜ[L] g₀ j) = _
    rw [map_sub, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, mul_one, one_mul]
  have hevalPair_M₃_1 : ∀ {Q₁ Q₂ : Place L E} (hQ₁ : Q₁ ∉ S_exc_init) (hQ₂ : Q₂ ∉ S_exc_init)
      (j : Fin q),
      evalPair hQ₁ hQ₂ (M₃ 1 j) = evalAt hQ₁ (g₁ j) := fun hQ₁ hQ₂ j ↦ by
    change Algebra.TensorProduct.productMap (evalAt hQ₁) (evalAt hQ₂) (g₁ j ⊗ₜ[L] 1) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  have hevalPair_M₃_2 : ∀ {Q₁ Q₂ : Place L E} (hQ₁ : Q₁ ∉ S_exc_init) (hQ₂ : Q₂ ∉ S_exc_init)
      (j : Fin q),
      evalPair hQ₁ hQ₂ (M₃ 2 j) = evalAt hQ₂ (g₁ j) := fun hQ₁ hQ₂ j ↦ by
    change Algebra.TensorProduct.productMap (evalAt hQ₁) (evalAt hQ₂) (1 ⊗ₜ[L] g₁ j) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
  have hsurj_M₃ : ∀ {Q₁ Q₂ : Place L E} (hQ₁ : Q₁ ∉ S_exc_init) (hQ₂ : Q₂ ∉ S_exc_init),
      Q₁ ≠ Q₂ →
      Function.Surjective (fun c : Fin q → L ↦ fun i : Fin 3 ↦
        ∑ j : Fin q, evalPair hQ₁ hQ₂ (M₃ i j) * c j) := by
    intro Q₁ Q₂ hQ₁ hQ₂ hne
    let ψ := evalPair hQ₁ hQ₂
    let J₃ : (Fin q → L) →ₗ[L] (Fin 3 → L) :=
      { toFun := fun c i ↦ ∑ j : Fin q, ψ (M₃ i j) * c j
        map_add' := fun c₁ c₂ ↦ by
          ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    have hQ₁_supp : Q₁ ∉ D_L.support := fun hs ↦
      hQ₁ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs)))
    have hQ₂_supp : Q₂ ∉ D_L.support := fun hs ↦
      hQ₂ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs)))
    let D' : Divisor L E :=
      D_L - (2 : ℤ) • WeilDivisor.ofPoint Q₁ - (2 : ℤ) • WeilDivisor.ofPoint Q₂
    have hD'_le : D' ≤ D_L := by
      have h1 : 0 ≤ (2 : ℤ) • WeilDivisor.ofPoint Q₁ :=
        zsmul_nonneg (WeilDivisor.ofPoint_nonneg Q₁) (by decide : (0 : ℤ) ≤ 2)
      have h2 : 0 ≤ (2 : ℤ) • WeilDivisor.ofPoint Q₂ :=
        zsmul_nonneg (WeilDivisor.ofPoint_nonneg Q₂) (by decide : (0 : ℤ) ≤ 2)
      exact sub_le_iff_le_add.mpr ((sub_le_self D_L h1).trans (le_add_of_nonneg_right h2))
    have hD'_deg : Divisor.degree D' = Divisor.degree D_L - 4 := by
      rw [Divisor.degree_sub, Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_zsmul,
        Divisor.degree_ofPoint, Divisor.degree_ofPoint,
        Q₁.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE,
        Q₂.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE]
      ring
    have hD'_dim : D'.dim = q - 4 := by
      have hd := hc₀ D' (by omega)
      omega
    have hker_le : LinearMap.ker J₃ ≤ (L1_V ⊔ R_V D').comap eV.toLinearMap := by
      intro c hc
      have hc0 : J₃ c 0 = 0 := congrFun hc 0
      have hc1 : J₃ c 1 = 0 := congrFun hc 1
      have hc2 : J₃ c 2 = 0 := congrFun hc 2
      let zR : R₁ := ∑ j : Fin q, c j • g₀ j
      have hz_eq : (zR : E) = (eV c : E) := by
        rw [heV_coe, hcoe_sum]
        refine Finset.sum_congr rfl fun j _ ↦ rfl
      let α₁ : L := evalAt hQ₁ zR
      let α₂ : L := evalAt hQ₂ zR
      have hα_eq : α₁ = α₂ := by
        have hsub : α₁ - α₂ = J₃ c 0 := by
          change evalAt hQ₁ (∑ j : Fin q, c j • g₀ j) - evalAt hQ₂ (∑ j : Fin q, c j • g₀ j) =
            ∑ j : Fin q, evalPair hQ₁ hQ₂ (M₃ 0 j) * c j
          rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, smul_eq_mul, smul_eq_mul,
            hevalPair_M₃_0 hQ₁ hQ₂ j]
          ring
        exact sub_eq_zero.mp (hsub.trans hc0)
      have hz1_Q₁ : (eV c : E) - algebraMap L E α₁ ∈ Q₁.filtration 1 := by
        rw [← hz_eq]
        exact sub_algebraMap_placeEvalAlgHom_mem_filtration_one hFE Q₁
          ⟨zR.val, hR₁_int hQ₁ zR.val zR.property⟩
      have hz1_Q₂ : (eV c : E) - algebraMap L E α₁ ∈ Q₂.filtration 1 := by
        rw [hα_eq, ← hz_eq]
        exact sub_algebraMap_placeEvalAlgHom_mem_filtration_one hFE Q₂
          ⟨zR.val, hR₁_int hQ₂ zR.val zR.property⟩
      have hDz_eq : derivativeOfSeparating hx (eV c : E) =
          ((∑ j : Fin q, c j • g₁ j : R₁) : E) := by
        rw [heV_coe, map_sum, hcoe_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Derivation.map_smul _ (c j) (bE j)
      have hDz_Q₁ : derivativeOfSeparating hx (eV c : E) ∈ Q₁.filtration 1 := by
        rw [hDz_eq]
        refine (placeEvalAlgHom_eq_zero_iff hFE Q₁
          ⟨_, hR₁_int hQ₁ _ (∑ j : Fin q, c j • g₁ j).property⟩).mp ?_
        change evalAt hQ₁ (∑ j : Fin q, c j • g₁ j) = 0
        rw [map_sum]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hc1
        rw [AlgHom.map_smul_of_tower, smul_eq_mul, mul_comm, ← hevalPair_M₃_1 hQ₁ hQ₂ j]
      have hDz_Q₂ : derivativeOfSeparating hx (eV c : E) ∈ Q₂.filtration 1 := by
        rw [hDz_eq]
        refine (placeEvalAlgHom_eq_zero_iff hFE Q₂
          ⟨_, hR₁_int hQ₂ _ (∑ j : Fin q, c j • g₁ j).property⟩).mp ?_
        change evalAt hQ₂ (∑ j : Fin q, c j • g₁ j) = 0
        rw [map_sum]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hc2
        rw [AlgHom.map_smul_of_tower, smul_eq_mul, mul_comm, ← hevalPair_M₃_2 hQ₁ hQ₂ j]
      obtain ⟨a₁, ha₁⟩ := hunif_x hQ₁
      obtain ⟨a₂, ha₂⟩ := hunif_x hQ₂
      have hz2_Q₁ : (eV c : E) - algebraMap L E α₁ ∈ Q₁.filtration 2 :=
        (mem_filtration_two_iff_deriv hFE hx ha₁ α₁).mpr ⟨hz1_Q₁, hDz_Q₁⟩
      have hz2_Q₂ : (eV c : E) - algebraMap L E α₁ ∈ Q₂.filtration 2 :=
        (mem_filtration_two_iff_deriv hFE hx ha₂ α₁).mpr ⟨hz1_Q₂, hDz_Q₂⟩
      refine hmem_L1_RV α₁ ?_
      by_cases hsub0 : (eV c : E) - algebraMap L E α₁ = 0
      · rw [hsub0]; exact zero_mem _
      · rw [mem_riemannRochSpace_iff_neg_le_ord hsub0]
        intro P
        by_cases hP1 : P = Q₁
        · subst hP1
          have hcoeff : D'.coeff P = -2 := by
            have h0 : D_L.coeff P = 0 := by
              simpa only [WeilDivisor.mem_support_iff, not_not] using hQ₁_supp
            simp [D', h0, WeilDivisor.coeff_ofPoint_of_ne hne]
          rw [hcoeff, neg_neg]
          exact (P.mem_filtration_iff_le_ord hsub0).mp hz2_Q₁
        · by_cases hP2 : P = Q₂
          · subst hP2
            have hcoeff : D'.coeff P = -2 := by
              have h0 : D_L.coeff P = 0 := by
                simpa only [WeilDivisor.mem_support_iff, not_not] using hQ₂_supp
              simp [D', h0, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hne)]
            rw [hcoeff, neg_neg]
            exact (P.mem_filtration_iff_le_ord hsub0).mp hz2_Q₂
          · have hcoeff : D'.coeff P = D_L.coeff P := by
              simp [D', WeilDivisor.coeff_ofPoint_of_ne hP1, WeilDivisor.coeff_ofPoint_of_ne hP2]
            rw [hcoeff]
            have hmem_DL : (eV c : E) - algebraMap L E α₁ ∈ riemannRochSpace D_L := by
              have h1 : algebraMap L E α₁ ∈ riemannRochSpace D_L := by
                rw [Algebra.algebraMap_eq_smul_one]
                exact Submodule.smul_mem _ α₁ (one_mem_riemannRochSpace_iff.mpr hD_L_nonneg)
              exact (riemannRochSpace D_L).sub_mem (eV c).property h1
            exact (mem_riemannRochSpace_iff_neg_le_ord hsub0).mp hmem_DL P
    have hfr_ker : Module.finrank L (LinearMap.ker J₃) ≤ q - 3 := by
      have h1 := Submodule.finrank_mono hker_le
      have h2 := hfr_L1_RV_le hD'_le
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker J₃
    rw [Module.finrank_fin_fun L] at hrn
    have hfr_range : Module.finrank L (LinearMap.range J₃) = 3 := by
      have hle : Module.finrank L (LinearMap.range J₃) ≤ 3 := by
        simpa [Module.finrank_fin_fun L] using Submodule.finrank_le (LinearMap.range J₃)
      omega
    have htop : LinearMap.range J₃ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfr_range, Module.finrank_fin_fun L])
    exact LinearMap.range_eq_top.mp htop
  let I₃ : Finset (Fin 3 → Fin q) :=
    Finset.univ.filter fun ι : Fin 3 → Fin q ↦
      Function.Injective ι ∧ (M₃.submatrix id ι).det ≠ 0
  have hex_H₃ : ∀ ι ∈ I₃, ∃ H : MvPolynomial (Fin q) L, H ≠ 0 ∧
      ∀ (ψ : R₂ →ₐ[L] L), ψ ((M₃.submatrix id ι).det) ≠ 0 →
      ∀ (c : Fin q → L), (∀ i : Fin 3, ∑ j : Fin q, ψ (M₃ i j) * c j = 0) →
        MvPolynomial.aeval c H = 0 := fun ι hι ↦ by
    obtain ⟨hι_inj, hι_det⟩ := (Finset.mem_filter.mp hι).2
    exact MvPolynomial.exists_ne_zero_aeval_eq_zero_of_linear_system
      hinj_R₂ htr_ℰ₂ M₃ hι_inj hι_det
  have hex_H1A : ∀ Q ∈ D_L.support, ∃ H : MvPolynomial (Fin q) L, H ≠ 0 ∧
      ∀ c : Fin q → L, (eV c : E) ∈ riemannRochSpace (D_L - WeilDivisor.ofPoint Q) →
        MvPolynomial.aeval c H = 0 := fun Q _ ↦ by
    let D' := D_L - WeilDivisor.ofPoint Q
    have hle : D' ≤ D_L := sub_le_self D_L (WeilDivisor.ofPoint_nonneg Q)
    have hdeg : Divisor.degree D' = Divisor.degree D_L - 1 := by
      rw [Divisor.degree_sub, Divisor.degree_ofPoint,
        Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE]
      ring
    have hdim : D'.dim = q - 1 := by
      have hd := hc₀ D' (by omega)
      omega
    let U := (R_V D').comap eV.toLinearMap
    have hU_ne : U ≠ ⊤ := by
      intro htop
      have hfr := hfr_comap_eV (R_V D')
      rw [show (R_V D').comap eV.toLinearMap = U from rfl, htop, finrank_top,
        Module.finrank_fin_fun L, hfr_RV hle, hdim] at hfr
      omega
    obtain ⟨H, hH0, hHvan⟩ := exists_linear_mvPolynomial_of_ne_top U hU_ne
    exact ⟨H, hH0, fun c hc ↦ hHvan c hc⟩
  let S_exc_fin : Finset (Place L E) := S_exc \ D_L.support
  have hex_H1B : ∀ Q ∈ S_exc_fin, ∃ H : MvPolynomial (Fin q) L, H ≠ 0 ∧
      ∀ (c : Fin q → L) (α : L),
        (eV c : E) - algebraMap L E α ∈ riemannRochSpace (D_L - (2 : ℤ) • WeilDivisor.ofPoint Q) →
          MvPolynomial.aeval c H = 0 := fun Q _ ↦ by
    let D' := D_L - (2 : ℤ) • WeilDivisor.ofPoint Q
    have hle : D' ≤ D_L := sub_le_self D_L
      (zsmul_nonneg (WeilDivisor.ofPoint_nonneg Q) (by decide : (0 : ℤ) ≤ 2))
    have hdeg : Divisor.degree D' = Divisor.degree D_L - 2 := by
      rw [Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint,
        Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE]
      ring
    have hdim : D'.dim = q - 2 := by
      have hd := hc₀ D' (by omega)
      omega
    let U := (L1_V ⊔ R_V D').comap eV.toLinearMap
    have hU_ne : U ≠ ⊤ := by
      intro htop
      have hfr := hfr_L1_RV_le hle
      rw [show (L1_V ⊔ R_V D').comap eV.toLinearMap = U from rfl, htop, finrank_top,
        Module.finrank_fin_fun L, hdim] at hfr
      omega
    obtain ⟨H, hH0, hHvan⟩ := exists_linear_mvPolynomial_of_ne_top U hU_ne
    exact ⟨H, hH0, fun c α hc ↦ hHvan c (hmem_L1_RV α hc)⟩
  let H1A_fn : Place L E → MvPolynomial (Fin q) L := fun Q ↦
    if hQ : Q ∈ D_L.support then (hex_H1A Q hQ).choose else 1
  let H1B_fn : Place L E → MvPolynomial (Fin q) L := fun Q ↦
    if hQ : Q ∈ S_exc_fin then (hex_H1B Q hQ).choose else 1
  let H3_fn : (Fin 3 → Fin q) → MvPolynomial (Fin q) L := fun ι ↦
    if hι : ι ∈ I₃ then (hex_H₃ ι hι).choose else 1
  let H_tot : MvPolynomial (Fin q) L :=
    (∏ Q ∈ D_L.support, H1A_fn Q) * (∏ Q ∈ S_exc_fin, H1B_fn Q) * H₂ * (∏ ι ∈ I₃, H3_fn ι)
  have hH_tot_ne0 : H_tot ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hH₂_ne0) ?_
    · refine Finset.prod_ne_zero_iff.mpr fun Q hQ ↦ ?_
      dsimp [H1A_fn]; rw [dite_eq_left_of_eq_true (eq_true hQ)]; exact (hex_H1A Q hQ).choose_spec.1
    · refine Finset.prod_ne_zero_iff.mpr fun Q hQ ↦ ?_
      dsimp [H1B_fn]; rw [dite_eq_left_of_eq_true (eq_true hQ)]; exact (hex_H1B Q hQ).choose_spec.1
    · refine Finset.prod_ne_zero_iff.mpr fun ι hι ↦ ?_
      dsimp [H3_fn]; rw [dite_eq_left_of_eq_true (eq_true hι)]; exact (hex_H₃ ι hι).choose_spec.1
  obtain ⟨cK, hcK⟩ :=
    MvPolynomial.exists_aeval_algebraMap_ne_zero_of_infinite (K := K) hH_tot_ne0
  let cL : Fin q → L := fun j ↦ algebraMap K L (cK j)
  let ev_cL : MvPolynomial (Fin q) L →ₐ[L] L := MvPolynomial.aeval cL
  have hcL_Htot : ev_cL H_tot ≠ 0 := hcK
  have hcL_dvd : ∀ {P : MvPolynomial (Fin q) L}, P ∣ H_tot → ev_cL P ≠ 0 := by
    rintro P ⟨K_rem, hPK⟩ hP0
    apply hcL_Htot
    rw [hPK, map_mul, hP0, zero_mul]
  have hcL_H1A : ∀ Q (hQ : Q ∈ D_L.support), MvPolynomial.aeval cL (hex_H1A Q hQ).choose ≠ 0 := by
    intro Q hQ
    have hdvd1 : H1A_fn Q ∣ ∏ P ∈ D_L.support, H1A_fn P := Finset.dvd_prod_of_mem H1A_fn hQ
    have hdvd : (hex_H1A Q hQ).choose ∣ H_tot := by
      have heq : H1A_fn Q = (hex_H1A Q hQ).choose := by
        dsimp [H1A_fn]; rw [dite_eq_left_of_eq_true (eq_true hQ)]
      rw [← heq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd1 _) _) _
    exact hcL_dvd hdvd
  have hcL_H1B : ∀ Q (hQ : Q ∈ S_exc_fin), MvPolynomial.aeval cL (hex_H1B Q hQ).choose ≠ 0 := by
    intro Q hQ
    have hdvd1 : H1B_fn Q ∣ ∏ P ∈ S_exc_fin, H1B_fn P := Finset.dvd_prod_of_mem H1B_fn hQ
    have hdvd : (hex_H1B Q hQ).choose ∣ H_tot := by
      have heq : H1B_fn Q = (hex_H1B Q hQ).choose := by
        dsimp [H1B_fn]; rw [dite_eq_left_of_eq_true (eq_true hQ)]
      rw [← heq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd1 _) _) _
    exact hcL_dvd hdvd
  have hcL_H₂ : MvPolynomial.aeval cL H₂ ≠ 0 :=
    hcL_dvd (dvd_mul_of_dvd_left (dvd_mul_left H₂ _) _)
  have hcL_H₃ : ∀ ι (hι : ι ∈ I₃), MvPolynomial.aeval cL (hex_H₃ ι hι).choose ≠ 0 := by
    intro ι hι
    have hdvd1 : H3_fn ι ∣ ∏ κ ∈ I₃, H3_fn κ := Finset.dvd_prod_of_mem H3_fn hι
    have hdvd : (hex_H₃ ι hι).choose ∣ H_tot := by
      have heq : H3_fn ι = (hex_H₃ ι hι).choose := by
        dsimp [H3_fn]; rw [dite_eq_left_of_eq_true (eq_true hι)]
      rw [← heq]
      exact dvd_mul_of_dvd_right hdvd1 _
    exact hcL_dvd hdvd
  let t : F := ∑ j : Fin q, cK j • (bF j : F)
  let tE : E := algebraMap F E t
  have htE_eV : tE = (eV cL : E) := by
    dsimp [tE, t, cL]
    rw [heV_coe, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K F E,
      IsScalarTower.algebraMap_apply K L E, ← Algebra.smul_def]
  have htE_D : tE ∈ riemannRochSpace D_L := htE_eV ▸ (eV cL).property
  have ht_poles : ∀ Q ∈ D_L.support, tE ∉ riemannRochSpace (D_L - WeilDivisor.ofPoint Q) := by
    intro Q hQ hmem
    rw [htE_eV] at hmem
    exact hcL_H1A Q hQ ((hex_H1A Q hQ).choose_spec.2 cL hmem)
  have hDL_nonempty : D_L.support.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Q_pole, hQ_pole⟩ := hDL_nonempty
  have hord_pole : Q_pole.ord tE = -1 := by
    have h := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint htE_D (ht_poles Q_pole hQ_pole)
    rwa [hD_L_red Q_pole hQ_pole] at h
  have htE_tr : Transcendental L tE := Q_pole.transcendental_of_ord_ne_zero (by omega)
  have ht_tr : Transcendental K t := by
    intro ⟨p, hp0, hpeval⟩
    refine htE_tr ⟨p.map (algebraMap K L), ?_, ?_⟩
    · intro hmap0
      obtain ⟨n, hn⟩ : ∃ n, p.coeff n ≠ 0 := by
        by_contra hall; push Not at hall; exact hp0 (by ext n; simpa using hall n)
      have hcn := congrArg (fun q : Polynomial L ↦ q.coeff n) hmap0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcn
      exact hn ((algebraMap K L).injective (hcn.trans (map_zero _).symm))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map,
        ← IsScalarTower.algebraMap_eq K L E, IsScalarTower.algebraMap_eq K F E,
        ← Polynomial.hom_eval₂]
      exact (congrArg (algebraMap F E) hpeval).trans (map_zero _)
  let algRFL : Algebra (RatFunc L) E := ratFuncAlgebraOfTranscendental htE_tr
  let _ : Algebra (RatFunc L) E := algRFL
  let instST : IsScalarTower L (RatFunc L) E := isScalarTower_ratFuncAlgebraOfTranscendental htE_tr
  let _ : IsScalarTower L (RatFunc L) E := instST
  let _ : FunctionField L E := isFunctionField_iff_functionField.mp hFE
  have hX_eq : algebraMap (RatFunc L) E RatFunc.X = tE :=
    algebraMap_ratFuncAlgebraOfTranscendental_X htE_tr
  obtain ⟨hram_inf, hram_fin⟩ :=
    ramification_of_simple_poles hFE hD_L_red htE_tr htE_D ht_poles
  have hunram_S_exc : ∀ Q ∈ S_exc, Q.ramificationIdx (RatFunc L) = 1 := by
    intro Q hQ
    by_cases hQ_supp : Q ∈ D_L.support
    · exact (hram_inf Q hQ_supp).2
    · have hQ_fin : Q ∈ S_exc_fin := Finset.mem_sdiff.mpr ⟨hQ, hQ_supp⟩
      obtain ⟨htQ, -, hord_e⟩ := hram_fin Q hQ_supp
      set α := placeEvalAlgHom hFE Q ⟨tE, htQ⟩
      by_contra he_ne1
      have he_pos : 1 ≤ Q.ramificationIdx (RatFunc L) := Place.ramificationIdx_pos (RatFunc L) Q
      have he_ge2 : (2 : ℤ) ≤ Q.ord (tE - algebraMap L E α) := by omega
      have hmem_1B : tE - algebraMap L E α ∈
          riemannRochSpace (D_L - (2 : ℤ) • WeilDivisor.ofPoint Q) := by
        by_cases h0 : tE - algebraMap L E α = 0
        · rw [h0]; exact zero_mem _
        · rw [mem_riemannRochSpace_iff_neg_le_ord h0]
          intro P
          by_cases hPQ : P = Q
          · subst hPQ
            have hc0 : D_L.coeff P = 0 := by
              simpa only [WeilDivisor.mem_support_iff, not_not] using hQ_supp
            simp only [WeilDivisor.coeff_sub, hc0, WeilDivisor.coeff_zsmul,
              WeilDivisor.coeff_ofPoint_self, mul_one, zero_sub, neg_neg]
            exact he_ge2
          · simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
              WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero, sub_zero]
            have hmem_DL : tE - algebraMap L E α ∈ riemannRochSpace D_L := by
              have h1 : algebraMap L E α ∈ riemannRochSpace D_L := by
                rw [Algebra.algebraMap_eq_smul_one]
                exact Submodule.smul_mem _ α (one_mem_riemannRochSpace_iff.mpr hD_L_nonneg)
              exact (riemannRochSpace D_L).sub_mem htE_D h1
            exact (mem_riemannRochSpace_iff_neg_le_ord h0).mp hmem_DL P
      rw [htE_eV] at hmem_1B
      exact hcL_H1B Q hQ_fin ((hex_H1B Q hQ_fin).choose_spec.2 cL α hmem_1B)
  have hram_le2 : ∀ Q : Place L E, Q.ramificationIdx (RatFunc L) ≤ 2 := by
    intro Q
    by_cases hQ : Q ∈ S_exc
    · rw [hunram_S_exc Q hQ]; decide
    · have hQ_init : Q ∉ S_exc_init := fun hi ↦ hQ (Finset.mem_union_left _ hi)
      have hQ_supp : Q ∉ D_L.support := fun hs ↦
        hQ_init (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs)))
      obtain ⟨htQ, -, hord_e⟩ := hram_fin Q hQ_supp
      set α := placeEvalAlgHom hFE Q ⟨tE, htQ⟩
      by_contra hgt2
      have hge3 : (3 : ℤ) ≤ Q.ord (tE - algebraMap L E α) := by omega
      have hsub_ne0 : tE - algebraMap L E α ≠ 0 := fun h0 ↦ by
        rw [h0, Place.ord_zero] at hge3; omega
      have hmem3 : tE - algebraMap L E α ∈ Q.filtration 3 :=
        (Q.mem_filtration_iff_le_ord hsub_ne0).mpr hge3
      obtain ⟨a, ha⟩ := hunif_x hQ_init
      obtain ⟨-, hDt1, hD2t1⟩ := (mem_filtration_three_iff_deriv2 hFE hx ha α).mp hmem3
      have hsys : ∀ i : Fin 2, ∑ j : Fin q, evalAt hQ_init (M₂ i j) * cL j = 0 := by
        intro i
        fin_cases i
        · have hDt_eq : derivativeOfSeparating hx tE =
              ((∑ j : Fin q, cL j • g₁ j : R₁) : E) := by
            rw [htE_eV, heV_coe, map_sum, hcoe_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Derivation.map_smul _ (cL j) (bE j)
          rw [hDt_eq] at hDt1
          have hev0 := (placeEvalAlgHom_eq_zero_iff hFE Q
            ⟨_, hR₁_int hQ_init _ (∑ j : Fin q, cL j • g₁ j).property⟩).mpr hDt1
          change evalAt hQ_init (∑ j : Fin q, cL j • g₁ j) = 0 at hev0
          rw [map_sum] at hev0
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hev0
          rw [AlgHom.map_smul_of_tower, smul_eq_mul, mul_comm]
        · have hD2t_eq : derivativeOfSeparating hx (derivativeOfSeparating hx tE) =
              ((∑ j : Fin q, cL j • g₂ j : R₁) : E) := by
            have hDt_eq : derivativeOfSeparating hx tE =
                ((∑ j : Fin q, cL j • g₁ j : R₁) : E) := by
              rw [htE_eV, heV_coe, map_sum, hcoe_sum]
              refine Finset.sum_congr rfl fun j _ ↦ Derivation.map_smul _ (cL j) (bE j)
            rw [hDt_eq, hcoe_sum, map_sum, hcoe_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Derivation.map_smul _ (cL j) (f₁ j)
          rw [hD2t_eq] at hD2t1
          have hev0 := (placeEvalAlgHom_eq_zero_iff hFE Q
            ⟨_, hR₁_int hQ_init _ (∑ j : Fin q, cL j • g₂ j).property⟩).mpr hD2t1
          change evalAt hQ_init (∑ j : Fin q, cL j • g₂ j) = 0 at hev0
          rw [map_sum] at hev0
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hev0
          rw [AlgHom.map_smul_of_tower, smul_eq_mul, mul_comm]
      exact hcL_H₂ (hH₂_van (evalAt hQ_init) (heval_Δ₂_ne0 hQ) cL hsys)
  refine ⟨t, ht_tr, htE_tr, algRFL, instST, inferInstance, hX_eq, fun P₀ ↦ ⟨?_, ?_⟩⟩
  · exact fun Q _ ↦ hram_le2 Q
  · intro Q₁ Q₂ hP₁ hP₂ he₁ he₂
    by_contra hne
    have hQ₁_nexc : Q₁ ∉ S_exc := fun h ↦ by rw [hunram_S_exc Q₁ h] at he₁; omega
    have hQ₂_nexc : Q₂ ∉ S_exc := fun h ↦ by rw [hunram_S_exc Q₂ h] at he₂; omega
    have hQ₁_init : Q₁ ∉ S_exc_init := fun hi ↦ hQ₁_nexc (Finset.mem_union_left _ hi)
    have hQ₂_init : Q₂ ∉ S_exc_init := fun hi ↦ hQ₂_nexc (Finset.mem_union_left _ hi)
    have hQ₁_supp : Q₁ ∉ D_L.support := fun hs ↦
      hQ₁_init (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs)))
    have hQ₂_supp : Q₂ ∉ D_L.support := fun hs ↦
      hQ₂_init (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs)))
    obtain ⟨htQ₁, hres₁, hord₁⟩ := hram_fin Q₁ hQ₁_supp
    obtain ⟨htQ₂, hres₂, hord₂⟩ := hram_fin Q₂ hQ₂_supp
    set α₁ := placeEvalAlgHom hFE Q₁ ⟨tE, htQ₁⟩
    set α₂ := placeEvalAlgHom hFE Q₂ ⟨tE, htQ₂⟩
    have hα_eq : α₁ = α₂ := Place.adicOfIrreducible_X_sub_C_injective
      (hres₁.symm.trans (hP₁.trans (hP₂.symm.trans hres₂)))
    let ψ := evalPair hQ₁_init hQ₂_init
    obtain ⟨ι₃, hι₃_inj, hdet₃_eval⟩ :=
      exists_inj_det_ne_zero_fin3 (M₃.map ψ) (hsurj_M₃ hQ₁_init hQ₂_init hne)
    have hψ_det₃ : ψ ((M₃.submatrix id ι₃).det) ≠ 0 := by
      have hmap : ψ ((M₃.submatrix id ι₃).det) = ((M₃.map ψ).submatrix id ι₃).det := by
        rw [← AlgHom.coe_toRingHom, RingHom.map_det]; rfl
      rwa [hmap]
    have hdet₃_ne0 : (M₃.submatrix id ι₃).det ≠ 0 :=
      fun h0 ↦ hψ_det₃ (by rw [h0, map_zero])
    have hι₃_mem : ι₃ ∈ I₃ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ι₃, hι₃_inj, hdet₃_ne0⟩
    have hge2_1 : (2 : ℤ) ≤ Q₁.ord (tE - algebraMap L E α₁) := by omega
    have hge2_2 : (2 : ℤ) ≤ Q₂.ord (tE - algebraMap L E α₂) := by omega
    have hsub1_ne0 : tE - algebraMap L E α₁ ≠ 0 := fun h0 ↦ by
      rw [h0, Place.ord_zero] at hge2_1; omega
    have hsub2_ne0 : tE - algebraMap L E α₂ ≠ 0 := fun h0 ↦ by
      rw [h0, Place.ord_zero] at hge2_2; omega
    obtain ⟨a₁, ha₁⟩ := hunif_x hQ₁_init
    obtain ⟨a₂, ha₂⟩ := hunif_x hQ₂_init
    have hDt_Q₁ : derivativeOfSeparating hx tE ∈ Q₁.filtration 1 :=
      ((mem_filtration_two_iff_deriv hFE hx ha₁ α₁).mp
        ((Q₁.mem_filtration_iff_le_ord hsub1_ne0).mpr hge2_1)).2
    have hDt_Q₂ : derivativeOfSeparating hx tE ∈ Q₂.filtration 1 :=
      ((mem_filtration_two_iff_deriv hFE hx ha₂ α₂).mp
        ((Q₂.mem_filtration_iff_le_ord hsub2_ne0).mpr hge2_2)).2
    have hDt_eq : derivativeOfSeparating hx tE =
        ((∑ j : Fin q, cL j • g₁ j : R₁) : E) := by
      rw [htE_eV, heV_coe, map_sum, hcoe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Derivation.map_smul _ (cL j) (bE j)
    have htE_R₁_eq : tE = ((∑ j : Fin q, cL j • g₀ j : R₁) : E) := by
      rw [htE_eV, heV_coe, hcoe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ rfl
    have hsys₃ : ∀ i : Fin 3, ∑ j : Fin q, ψ (M₃ i j) * cL j = 0 := by
      intro i
      fin_cases i
      · have hev1 : evalAt hQ₁_init (∑ j : Fin q, cL j • g₀ j) = α₁ := by
          change placeEvalAlgHom hFE Q₁ ⟨_, _⟩ = placeEvalAlgHom hFE Q₁ ⟨tE, htQ₁⟩
          congr 1
          exact Subtype.ext htE_R₁_eq.symm
        have hev2 : evalAt hQ₂_init (∑ j : Fin q, cL j • g₀ j) = α₂ := by
          change placeEvalAlgHom hFE Q₂ ⟨_, _⟩ = placeEvalAlgHom hFE Q₂ ⟨tE, htQ₂⟩
          congr 1
          exact Subtype.ext htE_R₁_eq.symm
        have hdiff0 : evalAt hQ₁_init (∑ j : Fin q, cL j • g₀ j) -
            evalAt hQ₂_init (∑ j : Fin q, cL j • g₀ j) = 0 := by
          rw [hev1, hev2, hα_eq, sub_self]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib] at hdiff0
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hdiff0
        change evalPair hQ₁_init hQ₂_init (M₃ 0 j) * cL j = _
        rw [hevalPair_M₃_0 hQ₁_init hQ₂_init j, AlgHom.map_smul_of_tower,
          AlgHom.map_smul_of_tower, smul_eq_mul, smul_eq_mul]
        ring
      · rw [hDt_eq] at hDt_Q₁
        have hev0 := (placeEvalAlgHom_eq_zero_iff hFE Q₁
          ⟨_, hR₁_int hQ₁_init _ (∑ j : Fin q, cL j • g₁ j).property⟩).mpr hDt_Q₁
        change evalAt hQ₁_init (∑ j : Fin q, cL j • g₁ j) = 0 at hev0
        rw [map_sum] at hev0
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hev0
        change evalPair hQ₁_init hQ₂_init (M₃ 1 j) * cL j = _
        rw [hevalPair_M₃_1 hQ₁_init hQ₂_init j, AlgHom.map_smul_of_tower, smul_eq_mul, mul_comm]
      · rw [hDt_eq] at hDt_Q₂
        have hev0 := (placeEvalAlgHom_eq_zero_iff hFE Q₂
          ⟨_, hR₁_int hQ₂_init _ (∑ j : Fin q, cL j • g₁ j).property⟩).mpr hDt_Q₂
        change evalAt hQ₂_init (∑ j : Fin q, cL j • g₁ j) = 0 at hev0
        rw [map_sum] at hev0
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hev0
        change evalPair hQ₁_init hQ₂_init (M₃ 2 j) * cL j = _
        rw [hevalPair_M₃_2 hQ₁_init hQ₂_init j, AlgHom.map_smul_of_tower, smul_eq_mul, mul_comm]
    exact hcL_H₃ ι₃ hι₃_mem ((hex_H₃ ι₃ hι₃_mem).choose_spec.2 ψ hψ_det₃ cL hsys₃)

end TauCeti.IsFunctionField
