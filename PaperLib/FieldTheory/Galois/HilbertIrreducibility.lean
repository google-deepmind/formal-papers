module

public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.FieldTheory.Galois.CurveDomination
public import PaperLib.FieldTheory.IntermediateField.JointDisjoint
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import PaperLib.FieldTheory.Galois.CurveBivariateModel
import PaperLib.FieldTheory.Galois.HilbertNumberField
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.FrobeniusEndomorphism
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Power

/-!
# Hilbert Irreducibility and Linearly Disjoint Curve Specializations

Over a Hilbertian field $E$ — in particular, any number field $E$ by Hilbert's irreducibility
theorem (Fried and Jarden, *Field Arithmetic*, 3rd ed., Springer, 2008, Theorem 13.4.2) — a
geometrically integral Galois cover $\pi \colon C \to \mathbb{P}^1_K$ over a subfield $K \subseteq
E$ admits an infinite sequence $(L_i)_{i \in \mathbb{N}}$ of finite extensions of $E$ inside an
algebraically closed ambient field $\Omega$ such that each $L_i / E$ has degree $\deg(\pi)$, every
finite subfamily $(L_i)_{i \in S}$ is jointly linearly disjoint over $E$, and $C(L_i) \neq
\emptyset$ for every $i \in \mathbb{N}$ (Fried and Jarden, Lemma 16.2.6).

All theorems in this file are proved unconditionally under standard Lean axioms by combining the
bivariate affine curve model from `PaperLib.FieldTheory.Galois.CurveBivariateModel` with Hilbert's
irreducibility theorem over number fields from `PaperLib.FieldTheory.Galois.HilbertNumberField`.

## Main declarations

- `IntermediateField.isLinearDisjointFamily_bot`,
  `IntermediateField.IsLinearDisjointFamily.pairwise_linearDisjoint`,
  `IntermediateField.pairwise_linearDisjoint_of_forall_finset`,
  `IntermediateField.bot_lt_of_two_le_finrank`,
  `IntermediateField.nonempty_sdiff_bot_of_bot_lt`,
  `IntermediateField.finrank_eq_one_of_isAlgClosed`: reusable linear-disjointness, properness, and
  algebraically-closed collapse lemmas proved under standard Lean axioms.
- `TauCeti.AlgebraicGeometry.RegularProperCurveCat.projectiveLineDoubleCover`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.degree_projectiveLineDoubleCover`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.isGaloisCover_projectiveLineDoubleCover`:
  explicit quadratic cover $z \mapsto z^2$ of $\mathbb{P}^1_k$, proved of degree $2$ and Galois in
  characteristic zero under standard Lean axioms.
- `AlgebraicGeometry.projectiveLineCurveInfinityRationalPoint`,
  `AlgebraicGeometry.nonempty_rationalPoint_projectiveLineCurve`,
  `AlgebraicGeometry.nonempty_rationalPoint_of_degree_eq_one`: canonical rational point at
  infinity on $\mathbb{P}^1_K$ and rational points on degree-one covers of $\mathbb{P}^1_K$.
- `AlgebraicGeometry.exists_linearDisjoint_specializations_of_galoisCover`: Fried–Jarden
  (*Field Arithmetic*, 3rd ed., Lemma 16.2.6 & Theorem 13.4.2) specialization theorem producing
  jointly linearly disjoint degree-$\deg(\pi)$ specializations over a number field $E$.
- `AlgebraicGeometry.exists_pairwise_linearDisjoint_specializations_of_galoisCover`,
  `AlgebraicGeometry.exists_linearDisjoint_specializations_of_galoisCover_self`,
  `AlgebraicGeometry.exists_pairwise_linearDisjoint_specializations_of_galoisCover_self`:
  pairwise linear-disjoint and same-base specializations.
- `AlgebraicGeometry.exists_linearDisjoint_specializations_of_degree_eq_one`,
  `AlgebraicGeometry.not_exists_specializations_of_isAlgClosed_of_two_le_degree`,
  `AlgebraicGeometry.not_exists_linearDisjoint_specializations_projectiveLineDoubleCover`:
  degree-one base case and algebraically-closed base sharpness theorems.

## References

* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped PaperLib.AlgebraicGeometry.Curves

universe u v w

namespace IntermediateField

section LinearDisjointHelpers

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- Any finite family of copies of the base field `⊥ : IntermediateField K L` is jointly linearly
disjoint over `K`. -/
theorem isLinearDisjointFamily_bot {ι : Type w} [Fintype ι] :
    IsLinearDisjointFamily (fun _ : ι ↦ (⊥ : IntermediateField K L)) := by
  rw [isLinearDisjointFamily_iff_finrank_iSup_eq_prod]
  have hsup : (⨆ _ : ι, (⊥ : IntermediateField K L)) = ⊥ := by simp
  rw [hsup]
  simp [IntermediateField.finrank_bot]

/-- Every jointly linearly disjoint finite family `E : ι → IntermediateField K L` is pairwise
linearly disjoint over `K`. -/
theorem IsLinearDisjointFamily.pairwise_linearDisjoint {ι : Type w} [Fintype ι]
    {E : ι → IntermediateField K L} (hE : IsLinearDisjointFamily E) :
    Pairwise fun i j ↦ (E i).LinearDisjoint (E j) := by
  classical
  intro i j hij
  let bi := Module.Basis.ofVectorSpace K (E i)
  let bj := Module.Basis.ofVectorSpace K (E j)
  refine LinearDisjoint.of_basis_mul bi bj ?_
  let s : ∀ k : ι, Set (E k) := fun k ↦
    {x : E k |
      (k = i ∧ ∃ a, (x : L) = (bi a : L)) ∨
      (k = j ∧ ∃ b, (x : L) = (bj b : L)) ∨
      (k ≠ i ∧ k ≠ j ∧ x = 1)}
  let v : ∀ k : ι, ↥(s k) → E k := fun _ x ↦ x.val
  have hv : ∀ k : ι, LinearIndependent K (v k) := fun k ↦ by
    by_cases hki : k = i
    · subst hki
      have hsub : s k ⊆ Set.range bi := by
        rintro x (⟨-, a, ha⟩ | ⟨hkj, -⟩ | ⟨hkk, -⟩)
        · exact ⟨a, Subtype.ext ha.symm⟩
        · exact absurd hkj hij
        · exact absurd rfl hkk
      exact (bi.linearIndependent.linearIndepOn_id.mono hsub).linearIndependent_restrict
    · by_cases hkj : k = j
      · subst hkj
        have hsub : s k ⊆ Set.range bj := by
          rintro x (⟨hji, -⟩ | ⟨-, b, hb⟩ | ⟨-, hkk, -⟩)
          · exact absurd hji hij.symm
          · exact ⟨b, Subtype.ext hb.symm⟩
          · exact absurd rfl hkk
        exact (bj.linearIndependent.linearIndepOn_id.mono hsub).linearIndependent_restrict
      · have h1 : ∀ x : ↥(s k), x.val = 1 := by
          rintro ⟨x, ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, hx⟩⟩
          · exact absurd h1 hki
          · exact absurd h2 hkj
          · exact hx
        refine linearIndependent_iff'.mpr fun t g hg m hm ↦ ?_
        have ht : t = {m} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hm, fun x _ ↦ Subtype.ext ((h1 x).trans (h1 m).symm)⟩
        rw [ht, Finset.sum_singleton] at hg
        change g m • (m.val : E k) = 0 at hg
        rw [h1 m, smul_eq_zero] at hg
        exact hg.resolve_right one_ne_zero
  have hli := hE v hv
  let emb : (Module.Basis.ofVectorSpaceIndex K (E i) ×
      Module.Basis.ofVectorSpaceIndex K (E j)) → ∀ k : ι, ↥(s k) := fun p k ↦
    if hki : k = i then
      ⟨hki ▸ bi p.1, Or.inl ⟨hki, p.1, by subst hki; rfl⟩⟩
    else if hkj : k = j then
      ⟨hkj ▸ bj p.2, Or.inr (Or.inl ⟨hkj, p.2, by subst hkj; rfl⟩)⟩
    else
      ⟨1, Or.inr (Or.inr ⟨hki, hkj, rfl⟩)⟩
  have hemb_inj : Function.Injective emb := by
    intro p₁ p₂ hp
    have h1 : (emb p₁ i).val = (emb p₂ i).val := congrArg Subtype.val (congrFun hp i)
    have h2 : (emb p₁ j).val = (emb p₂ j).val := congrArg Subtype.val (congrFun hp j)
    simp only [emb, dite_true] at h1
    simp only [emb, hij.symm, dite_false, dite_true] at h2
    exact Prod.ext (bi.injective h1) (bj.injective h2)
  have hcomp :
      (fun p : Module.Basis.ofVectorSpaceIndex K (E i) ×
          Module.Basis.ofVectorSpaceIndex K (E j) ↦
        (bi p.1 : L) * (bj p.2 : L)) =
      (fun f : ∀ k : ι, ↥(s k) ↦ ∏ k : ι, ((v k (f k) : E k) : L)) ∘ emb := by
    ext p
    simp only [Function.comp_apply]
    have hpair : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hpair]
    · rw [Finset.prod_pair hij]
      have hvi : ((v i (emb p i) : E i) : L) = (bi p.1 : L) := by simp [v, emb]
      have hvj : ((v j (emb p j) : E j) : L) = (bj p.2 : L) := by simp [v, emb, hij.symm]
      rw [hvi, hvj]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [v, emb, hk.1, hk.2]
  rw [hcomp]
  exact hli.comp emb hemb_inj

/-- If every finite subfamily of `E : ι → IntermediateField K L` is jointly linearly disjoint over
`K`, then `E` is pairwise linearly disjoint over `K`. -/
theorem pairwise_linearDisjoint_of_forall_finset {ι : Type w}
    {E : ι → IntermediateField K L}
    (h : ∀ S : Finset ι, IsLinearDisjointFamily (fun i : S ↦ E i.val)) :
    Pairwise fun i j ↦ (E i).LinearDisjoint (E j) := by
  classical
  intro i j hij
  have hpair := (h {i, j}).pairwise_linearDisjoint
  have hne : (⟨i, Finset.mem_insert_self i {j}⟩ : ({i, j} : Finset ι)) ≠
      ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ :=
    fun heq ↦ hij (congrArg Subtype.val heq)
  exact hpair hne

/-- Any intermediate field `E : IntermediateField K L` with `2 ≤ Module.finrank K E` strictly
contains `⊥`. -/
theorem bot_lt_of_two_le_finrank {E : IntermediateField K L} (hd : 2 ≤ Module.finrank K E) :
    ⊥ < E := by
  refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
  rw [← hEq, IntermediateField.finrank_bot] at hd
  omega

/-- Every proper intermediate field `⊥ < E` contains an element of `L` outside `⊥`. -/
theorem nonempty_sdiff_bot_of_bot_lt {E : IntermediateField K L} (hE : ⊥ < E) :
    ((E : Set L) \ (⊥ : IntermediateField K L)).Nonempty := by
  by_contra! hemp
  exact hE.not_ge fun x hx ↦ by_contra fun hxbot ↦ Set.notMem_empty x (hemp ▸ ⟨hx, hxbot⟩)

/-- Over an algebraically closed base field `K`, every finite-dimensional intermediate field
`E : IntermediateField K L` has `Module.finrank K E = 1`. -/
theorem finrank_eq_one_of_isAlgClosed [IsAlgClosed K] (E : IntermediateField K L)
    [FiniteDimensional K E] : Module.finrank K E = 1 := by
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic E, IntermediateField.finrank_bot]

end LinearDisjointHelpers

end IntermediateField

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

section DoubleCover

open scoped nonZeroDivisors

private lemma aeval_X_sq_eq_algebraMap_comp {k : Type u} [Field k] (p : Polynomial k) :
    Polynomial.aeval (RatFunc.X ^ 2 : RatFunc k) p =
      algebraMap (Polynomial k) (RatFunc k) (p.comp (Polynomial.X ^ 2)) := by
  have hX2 : Polynomial.aeval (RatFunc.X : RatFunc k) (Polynomial.X ^ 2 : Polynomial k) =
      RatFunc.X ^ 2 := by simp
  rw [← hX2, ← Polynomial.aeval_comp, RatFunc.aeval_X_left_eq_algebraMap]

private lemma aeval_X_sq_injective (k : Type u) [Field k] :
    Function.Injective
      (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc k) : Polynomial k →ₐ[k] RatFunc k) := by
  intro p q hpq
  apply sub_eq_zero.mp
  set r := p - q
  have hr : Polynomial.aeval (RatFunc.X ^ 2 : RatFunc k) r = 0 := by
    simpa [r, map_sub, sub_eq_zero] using hpq
  rw [aeval_X_sq_eq_algebraMap_comp] at hr
  have hr_comp : r.comp (Polynomial.X ^ 2) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).mp hr
  by_contra hr0
  by_cases hd0 : r.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd0
    rw [← hc, Polynomial.C_comp] at hr_comp
    exact hr0 (hc ▸ hr_comp)
  · have hdeg := Polynomial.natDegree_comp (p := r) (q := (Polynomial.X ^ 2 : Polynomial k))
    rw [hr_comp, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow] at hdeg
    omega

/-- The `k`-algebra endomorphism `z(X) ↦ z(X^2)` on `RatFunc k`. -/
private noncomputable def ratFuncSqEndo (k : Type u) [Field k] :
    RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.liftAlgHom (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc k))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_X_sq_injective k))

private lemma ratFuncSqEndo_X (k : Type u) [Field k] :
    ratFuncSqEndo k RatFunc.X = RatFunc.X ^ 2 := by
  rw [ratFuncSqEndo, RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X, map_one, div_one]
  simp

private lemma ratFuncSqEndo_intDegree_even {k : Type u} [Field k] (g : RatFunc k) :
    Even (ratFuncSqEndo k g).intDegree := by
  by_cases hg : g = 0
  · subst hg; simp
  · have hden0 : g.denom ≠ 0 := RatFunc.denom_ne_zero g
    have hg_decomp : g = algebraMap (Polynomial k) (RatFunc k) g.num /
        algebraMap (Polynomial k) (RatFunc k) g.denom := (RatFunc.num_div_denom g).symm
    have hval : ratFuncSqEndo k g =
        algebraMap (Polynomial k) (RatFunc k) (g.num.comp (Polynomial.X ^ 2)) /
          algebraMap (Polynomial k) (RatFunc k) (g.denom.comp (Polynomial.X ^ 2)) := by
      conv_lhs => rw [hg_decomp]
      rw [ratFuncSqEndo, RatFunc.liftAlgHom_apply_div, aeval_X_sq_eq_algebraMap_comp,
        aeval_X_sq_eq_algebraMap_comp]
    have hdc0 : g.denom.comp (Polynomial.X ^ 2) ≠ 0 := fun h0 ↦ hden0 <|
      aeval_X_sq_injective k (by
        rw [aeval_X_sq_eq_algebraMap_comp, h0, map_zero, map_zero])
    have hinj := IsFractionRing.injective (Polynomial k) (RatFunc k)
    have hden_rf0 : algebraMap (Polynomial k) (RatFunc k) (g.denom.comp (Polynomial.X ^ 2)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hdc0
    have hmul : ratFuncSqEndo k g *
        algebraMap (Polynomial k) (RatFunc k) (g.denom.comp (Polynomial.X ^ 2)) =
        algebraMap (Polynomial k) (RatFunc k) (g.num.comp (Polynomial.X ^ 2)) := by
      rw [hval, div_mul_cancel₀ _ hden_rf0]
    have hsq0 : ratFuncSqEndo k g ≠ 0 :=
      (map_ne_zero_iff _ (ratFuncSqEndo k).injective).mpr hg
    have hint := congrArg RatFunc.intDegree hmul
    rw [RatFunc.intDegree_mul hsq0 hden_rf0, RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial, Polynomial.natDegree_comp, Polynomial.natDegree_comp,
      Polynomial.natDegree_X_pow] at hint
    exact ⟨(g.num.natDegree : ℤ) - g.denom.natDegree, by omega⟩

private lemma X_notMem_fieldRange_ratFuncSqEndo (k : Type u) [Field k] :
    (RatFunc.X : RatFunc k) ∉ (ratFuncSqEndo k).fieldRange := by
  rintro ⟨g, hg⟩
  change ratFuncSqEndo k g = RatFunc.X at hg
  have hev := ratFuncSqEndo_intDegree_even g
  rw [hg, RatFunc.intDegree_X] at hev
  rcases hev with ⟨m, hm⟩
  omega

private lemma adjoin_X_fieldRange_ratFuncSqEndo (k : Type u) [Field k] :
    IntermediateField.adjoin (ratFuncSqEndo k).fieldRange
      ({RatFunc.X} : Set (RatFunc k)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  let L : IntermediateField (ratFuncSqEndo k).fieldRange (RatFunc k) :=
    IntermediateField.adjoin (ratFuncSqEndo k).fieldRange ({RatFunc.X} : Set (RatFunc k))
  have hX : (RatFunc.X : RatFunc k) ∈ L :=
    IntermediateField.subset_adjoin (ratFuncSqEndo k).fieldRange _ (Set.mem_singleton _)
  have hK : ∀ c : k, algebraMap k (RatFunc k) c ∈ L := fun c ↦ by
    have hc : algebraMap k (RatFunc k) c ∈ (ratFuncSqEndo k).fieldRange :=
      ⟨algebraMap k (RatFunc k) c, (ratFuncSqEndo k).commutes c⟩
    exact L.algebraMap_mem ⟨algebraMap k (RatFunc k) c, hc⟩
  have hpoly : ∀ p : Polynomial k, algebraMap (Polynomial k) (RatFunc k) p ∈ L := fun p ↦ by
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact L.mul_mem (hK a) (L.pow_mem hX n)
  have hf : f ∈ L := by
    rw [← RatFunc.num_div_denom f]
    exact L.div_mem (hpoly f.num) (hpoly f.denom)
  exact hf

private lemma minpoly_X_fieldRange_ratFuncSqEndo (k : Type u) [Field k] :
    let F₀ := (ratFuncSqEndo k).fieldRange
    minpoly F₀ (RatFunc.X : RatFunc k) =
      Polynomial.X ^ 2 - Polynomial.C ⟨RatFunc.X ^ 2, ⟨RatFunc.X, ratFuncSqEndo_X k⟩⟩ := by
  intro F₀
  let t : F₀ := ⟨RatFunc.X ^ 2, ⟨RatFunc.X, ratFuncSqEndo_X k⟩⟩
  let P : Polynomial F₀ := Polynomial.X ^ 2 - Polynomial.C t
  have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C t two_ne_zero
  have haeval : Polynomial.aeval (RatFunc.X : RatFunc k) P = 0 := by simp [P, t]
  have hint : IsIntegral F₀ (RatFunc.X : RatFunc k) := ⟨P, hmonic, haeval⟩
  have hdvd : minpoly F₀ (RatFunc.X : RatFunc k) ∣ P := minpoly.dvd F₀ _ haeval
  have hPdeg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := t)
  have hle : (minpoly F₀ (RatFunc.X : RatFunc k)).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdvd hmonic.ne_zero).trans_eq hPdeg
  have hpos : 0 < (minpoly F₀ (RatFunc.X : RatFunc k)).natDegree := minpoly.natDegree_pos hint
  have hne1 : (minpoly F₀ (RatFunc.X : RatFunc k)).natDegree ≠ 1 := by
    intro h1
    have hd1 : (minpoly F₀ (RatFunc.X : RatFunc k)).degree = 1 :=
      (Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).mpr h1
    obtain ⟨y, hy⟩ := RingHom.mem_range.mp
      (minpoly.mem_range_of_degree_eq_one F₀ (RatFunc.X : RatFunc k) hd1)
    exact X_notMem_fieldRange_ratFuncSqEndo k (hy ▸ y.property)
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic hdvd
    (by omega)).symm

private lemma finrank_fieldRange_ratFuncSqEndo (k : Type u) [Field k] :
    Module.finrank (ratFuncSqEndo k).fieldRange (RatFunc k) = 2 := by
  open scoped _root_.IntermediateField in
  let F₀ := (ratFuncSqEndo k).fieldRange
  let P : Polynomial F₀ :=
    Polynomial.X ^ 2 - Polynomial.C ⟨RatFunc.X ^ 2, ⟨RatFunc.X, ratFuncSqEndo_X k⟩⟩
  have hint : IsIntegral F₀ (RatFunc.X : RatFunc k) :=
    ⟨P, Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [P]⟩
  have htop : F₀⟮RatFunc.X⟯ = ⊤ := adjoin_X_fieldRange_ratFuncSqEndo k
  calc Module.finrank F₀ (RatFunc k)
      = Module.finrank F₀ ↥(⊤ : IntermediateField F₀ (RatFunc k)) :=
        (IntermediateField.topEquiv (F := F₀) (E := RatFunc k)).toLinearEquiv.finrank_eq.symm
    _ = Module.finrank F₀ ↥F₀⟮RatFunc.X⟯ := by rw [htop]
    _ = (minpoly F₀ (RatFunc.X : RatFunc k)).natDegree := IntermediateField.adjoin.finrank hint
    _ = 2 := by rw [minpoly_X_fieldRange_ratFuncSqEndo k, Polynomial.natDegree_X_pow_sub_C]

/-- The quadratic cover `projectiveLineCurve k ⟶ projectiveLineCurve k` induced by `z ↦ z^2` on
`RatFunc k` via `projectiveLineCurveFunctionFieldEquiv k`. -/
noncomputable def projectiveLineDoubleCover (k : Type u) [Field k] :
    PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k ⟶
      PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k :=
  homOfAlgHom
    (((projectiveLineCurveFunctionFieldEquiv k).symm.toAlgHom.comp (ratFuncSqEndo k)).comp
      (projectiveLineCurveFunctionFieldEquiv k).toAlgHom)

/-- Over any field `k`, the quadratic cover `projectiveLineDoubleCover k` has degree `2`. -/
@[simp, grind =]
theorem degree_projectiveLineDoubleCover (k : Type u) [Field k] :
    PaperLib.AlgebraicGeometry.Curves.Hom.degree (projectiveLineDoubleCover k) = 2 := by
  let e :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField ≃ₐ[k]
        RatFunc k :=
    projectiveLineCurveFunctionFieldEquiv k
  let φ :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField →ₐ[k]
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField :=
    (e.symm.toAlgHom.comp (ratFuncSqEndo k)).comp e.toAlgHom
  have hfun : (projectiveLineDoubleCover k).hom.functionFieldAlgHom k = φ :=
    functionFieldAlgHom_homOfAlgHom φ
  rw [PaperLib.AlgebraicGeometry.Curves.Hom.degree_def, hfun]
  let eSub : φ.fieldRange ≃+* (ratFuncSqEndo k).fieldRange :=
    { toFun := fun x ↦ ⟨e x.val, by
        rcases x.property with ⟨y, hy⟩
        refine ⟨e y, ?_⟩
        change ratFuncSqEndo k (e y) = e x.val
        rw [← hy]
        change ratFuncSqEndo k (e y) = e (e.symm (ratFuncSqEndo k (e y)))
        exact (e.apply_symm_apply _).symm⟩
      invFun := fun z ↦ ⟨e.symm z.val, by
        rcases z.property with ⟨w, hw⟩
        change ratFuncSqEndo k w = z.val at hw
        refine ⟨e.symm w, ?_⟩
        change e.symm (ratFuncSqEndo k (e (e.symm w))) = e.symm z.val
        rw [e.apply_symm_apply, hw]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.val y.val) }
  have hcomm : (algebraMap (ratFuncSqEndo k).fieldRange (RatFunc k)).comp eSub.toRingHom =
      e.toRingEquiv.toRingHom.comp
        (algebraMap φ.fieldRange
          (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField) := by
    ext x; rfl
  have hrk := Algebra.rank_eq_of_equiv_equiv eSub e.toRingEquiv hcomm
  have hfr :
      Module.finrank φ.fieldRange
          (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField =
        Module.finrank (ratFuncSqEndo k).fieldRange (RatFunc k) := by
    rw [Module.finrank, Module.finrank, hrk]
  exact hfr.trans (finrank_fieldRange_ratFuncSqEndo k)

/-- Over any field `k` of characteristic zero, `projectiveLineDoubleCover k` is a Galois cover of
`projectiveLineCurve k`. -/
theorem isGaloisCover_projectiveLineDoubleCover (k : Type u) [Field k] [CharZero k] :
    (projectiveLineDoubleCover k).IsGaloisCover := by
  let e :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField ≃ₐ[k]
        RatFunc k :=
    projectiveLineCurveFunctionFieldEquiv k
  let φ :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField →ₐ[k]
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField :=
    (e.symm.toAlgHom.comp (ratFuncSqEndo k)).comp e.toAlgHom
  have hfun : (projectiveLineDoubleCover k).hom.functionFieldAlgHom k = φ :=
    functionFieldAlgHom_homOfAlgHom φ
  let _ :
      Algebra
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField :=
    PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra (projectiveLineDoubleCover k)
  let ψ_alg :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField →ₐ[k]
        RatFunc k :=
    (ratFuncSqEndo k).comp e.toAlgHom
  let _ :
      Algebra
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
        (RatFunc k) :=
    ψ_alg.toRingHom.toAlgebra
  have _ :
      CharZero (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField :=
    charZero_of_injective_algebraMap
      (algebraMap k
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField).injective
  have _ : CharZero (RatFunc k) :=
    charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have halgRF :
      ∀ w : (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField,
        algebraMap
            (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
            (RatFunc k) w =
          ratFuncSqEndo k (e w) := fun _ ↦ rfl
  let e_alg_symm :=
    AlgEquiv.ofCommutes
      (R := (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField)
      e.symm.toRingEquiv fun w ↦ by
        change e.symm (algebraMap _ _ w) = algebraMap _ _ w
        rw [PaperLib.AlgebraicGeometry.Curves.Hom.algebraMap_functionFieldAlgebra_apply,
          hfun, halgRF]
        rfl
  have hrange_eq : ψ_alg.fieldRange = (ratFuncSqEndo k).fieldRange := by
    ext z
    simp only [AlgHom.mem_fieldRange, ψ_alg, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨e w, hw⟩, fun ⟨r, hr⟩ ↦ ⟨e.symm r, by rw [e.apply_symm_apply, hr]⟩⟩
  have _ : FiniteDimensional ψ_alg.fieldRange (RatFunc k) := by
    rw [hrange_eq]
    exact Module.finite_of_finrank_pos (by rw [finrank_fieldRange_ratFuncSqEndo]; omega)
  have _ :
      FiniteDimensional
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
        (RatFunc k) :=
    ψ_alg.finiteDimensional_of_fieldRange fun _ ↦ rfl
  let P :
      Polynomial
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField :=
    Polynomial.X ^ 2 - Polynomial.C (e.symm RatFunc.X)
  have hmapP : P.map (algebraMap _ (RatFunc k)) =
      (Polynomial.X - Polynomial.C RatFunc.X) * (Polynomial.X + Polynomial.C RatFunc.X) := by
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [halgRF, e.apply_symm_apply, ratFuncSqEndo_X, map_pow]
    ring
  have hsplitP : Polynomial.Splits (P.map (algebraMap _ (RatFunc k))) := by
    rw [hmapP]
    have h1 : Polynomial.Splits (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc k)) :=
      Polynomial.Splits.X_sub_C RatFunc.X
    have h2 : Polynomial.Splits (Polynomial.X + Polynomial.C (RatFunc.X : RatFunc k)) := by
      have heq : (Polynomial.X + Polynomial.C (RatFunc.X : RatFunc k)) =
          Polynomial.X - Polynomial.C (-RatFunc.X) := by simp [sub_neg_eq_add]
      rw [heq]
      exact Polynomial.Splits.X_sub_C (-RatFunc.X)
    exact h1.mul h2
  have haevalP : Polynomial.aeval (RatFunc.X : RatFunc k) P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, halgRF, e.apply_symm_apply, ratFuncSqEndo_X,
      sub_self]
  have _ : Polynomial.IsSplittingField
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
      (RatFunc k) P := by
    refine ⟨hsplitP, le_antisymm le_top fun z _ ↦ ?_⟩
    let S :
        Subalgebra
          (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
          (RatFunc k) :=
      Algebra.adjoin _ (P.rootSet (RatFunc k))
    change z ∈ S
    have hX_mem : (RatFunc.X : RatFunc k) ∈ S := by
      refine Algebra.subset_adjoin ?_
      rw [Polynomial.mem_rootSet_of_ne (Polynomial.monic_X_pow_sub_C _ two_ne_zero).ne_zero]
      exact haevalP
    let L :
        IntermediateField
          (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
          (RatFunc k) :=
      IntermediateField.adjoin _ ({RatFunc.X} : Set (RatFunc k))
    have hIntX :
        IsIntegral
          (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
          (RatFunc.X : RatFunc k) :=
      ⟨P, Polynomial.monic_X_pow_sub_C _ two_ne_zero, haevalP⟩
    have hzL : z ∈ L := by
      rw [← RatFunc.num_div_denom z]
      have hXL : (RatFunc.X : RatFunc k) ∈ L :=
        IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      have hKL : ∀ c : k, algebraMap k (RatFunc k) c ∈ L := fun c ↦ by
        have hc :
            algebraMap
                (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
                (RatFunc k) (algebraMap k _ c) = algebraMap k (RatFunc k) c := by
          rw [halgRF, AlgEquiv.commutes, AlgHom.commutes]
        rw [← hc]
        exact L.algebraMap_mem _
      have hpolyL : ∀ p : Polynomial k, algebraMap (Polynomial k) (RatFunc k) p ∈ L := fun p ↦ by
        rw [← RatFunc.aeval_X_left_eq_algebraMap]
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
        | monomial n a =>
          rw [Polynomial.aeval_monomial]
          exact L.mul_mem (hKL a) (L.pow_mem hXL n)
      exact L.div_mem (hpolyL z.num) (hpolyL z.denom)
    change z ∈ L.toSubalgebra at hzL
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x hx ↦ (Set.mem_singleton_iff.mp hx ▸ hIntX).isAlgebraic)] at hzL
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hX_mem) hzL
  have _ :
      Normal
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
        (RatFunc k) :=
    Normal.of_isSplittingField P
  have _ :
      IsGalois
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField
        (RatFunc k) := {}
  rw [Hom.isGaloisCover_iff]
  exact IsGalois.of_algEquiv e_alg_symm

end DoubleCover

end TauCeti.AlgebraicGeometry.RegularProperCurveCat

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.RegularProperCurveCat

/-! ### 1. Rational points on `ℙ¹_K` and degree-one covers -/

/-- Canonical `L`-rational point at infinity on `projectiveLineCurve K` for any `K`-algebra field
`L`, obtained by scalar extension of `projectiveLine.infinitySection K`. -/
noncomputable def projectiveLineCurveInfinityRationalPoint
    (K L : Type u) [Field K] [Field L] [Algebra K L] :
    ((PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme ↘
      Spec (.of K)).RationalPoint L :=
  let pK :
      ((PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme ↘
        Spec (.of K)).RationalPoint K :=
    Scheme.Hom.RationalPoint.mk (projectiveLine.infinitySection K) <| by
      have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
        have hring : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := rfl
        rw [hring, Spec.map_id]
      rw [hid]
      exact projectiveLine.infinitySection_over K
  pK.extendScalars (Algebra.ofId K L)

/-- Over any field `K` and any `K`-algebra field `L`, `projectiveLineCurve K` possesses an
`L`-rational point. -/
theorem nonempty_rationalPoint_projectiveLineCurve
    (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Nonempty (((PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme ↘
      Spec (.of K)).RationalPoint L) :=
  ⟨projectiveLineCurveInfinityRationalPoint K L⟩

/-- Every degree-one morphism `π : C ⟶ projectiveLineCurve K` in `RegularProperCurveCat K` is an
isomorphism over `K`, hence `C` admits an `L`-rational point over every `K`-algebra field `L`. -/
theorem nonempty_rationalPoint_of_degree_eq_one
    {K : Type u} (L : Type u) [Field K] [Field L] [Algebra K L]
    {C : RegularProperCurveCat K}
    (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K)
    (hdeg : PaperLib.AlgebraicGeometry.Curves.Hom.degree π = 1) :
    Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L) := by
  have : IsIso π := (PaperLib.AlgebraicGeometry.Curves.Hom.isIso_iff_degree_eq_one π).mpr hdeg
  exact ⟨Scheme.Hom.RationalPoint.map (comp_over (inv π).hom (Spec (.of K)))
    (projectiveLineCurveInfinityRationalPoint K L)⟩

/-! ### 2. Hilbert irreducibility specialization theorem and corollaries -/

section SpecializationProof

open Polynomial
open scoped TensorProduct IntermediateField

private structure PrefixSpec {K E Ω : Type u} [Field K] [Field E] [Algebra K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω]
    (C : RegularProperCurveCat K) (d : ℕ) (n : ℕ) where
  fields : Fin n → IntermediateField E Ω
  fin : ∀ i, FiniteDimensional E (fields i)
  rank : ∀ i, Module.finrank E (fields i) = d
  supFin : FiniteDimensional E ↥(⨆ i, fields i)
  supRank : Module.finrank E ↥(⨆ i, fields i) = d ^ n
  pts : ∀ i, Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint (fields i))

private lemma exists_next_specialization
    {K E Ω : Type u} [Field K] [Field E] [NumberField E] [Algebra K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω] [IsAlgClosed Ω]
    (C : RegularProperCurveCat K)
    {F : Polynomial (Polynomial K)} {Q : Polynomial K} {d : ℕ}
    (hF_monic : F.Monic) (hF_deg : F.natDegree = d) (hQ : Q ≠ 0)
    (hF_geom : ∀ {M : Type u} [Field M] [Algebra K M],
      Irreducible ((F.map (Polynomial.mapRingHom (algebraMap K M))).map
        (algebraMap (Polynomial M) (RatFunc M))))
    (hLift : ∀ {L : Type u} [Field L] [Algebra K L] (a b : L),
      Polynomial.aeval a Q ≠ 0 →
      (F.map (Polynomial.aeval a).toRingHom).eval b = 0 →
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L))
    (M : IntermediateField E Ω) [FiniteDimensional E M] :
    ∃ L : IntermediateField E Ω,
      FiniteDimensional E L ∧
      Module.finrank E L = d ∧
      FiniteDimensional E ↥(M ⊔ L) ∧
      Module.finrank E ↥(M ⊔ L) = Module.finrank E M * d ∧
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L) := by
  let _ : Algebra K M := ((algebraMap E M).comp (algebraMap K E)).toAlgebra
  have _ : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K M Ω := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap K Ω r = algebraMap E Ω (algebraMap K E r)
    exact IsScalarTower.algebraMap_apply K E Ω r
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  have _ : FiniteDimensional ℚ M := Module.Finite.trans (R := ℚ) E ↥M
  let F_M : Polynomial (Polynomial M) := F.map (Polynomial.mapRingHom (algebraMap K M))
  have hF_M_monic : F_M.Monic := hF_monic.map _
  have hF_M_irr : Irreducible (F_M.map (algebraMap (Polynomial M) (RatFunc M))) := hF_geom (M := M)
  let Q_M : Polynomial M := Q.map (algebraMap K M)
  have hQ_M_ne : Q_M ≠ 0 := by
    intro h0
    exact hQ (Polynomial.map_injective (algebraMap K M) (algebraMap K M).injective
      (h0.trans (Polynomial.map_zero _).symm))
  obtain ⟨a, hQa, hpa_irr⟩ :=
    PaperLib.FieldTheory.Galois.exists_irreducible_eval_of_finiteDimensional_rat
      F_M hF_M_monic hF_M_irr Q_M hQ_M_ne
  let a_E : E := algebraMap ℚ E a
  have ha_EM : algebraMap E M a_E = algebraMap ℚ M a :=
    DFunLike.congr_fun
      (Subsingleton.elim ((algebraMap E M).comp (algebraMap ℚ E)) (algebraMap ℚ M)) a
  let p_E : Polynomial E := F.map (Polynomial.aeval a_E).toRingHom
  have hp_E_monic : p_E.Monic := hF_monic.map _
  have hp_E_deg : p_E.natDegree = d := (hF_monic.natDegree_map _).trans hF_deg
  have hp_EM : p_E.map (algebraMap E M) = F_M.map (Polynomial.evalRingHom (algebraMap ℚ M a)) := by
    dsimp only [p_E, F_M]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.coe_evalRingHom, Polynomial.eval_C]
      exact (IsScalarTower.algebraMap_apply K E M r).symm
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X, Polynomial.coe_mapRingHom, Polynomial.map_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_X, ha_EM]
  have hp_E_irr : Irreducible p_E := by
    refine ⟨fun hu ↦ hpa_irr.not_isUnit
        (hp_EM ▸ hu.map (Polynomial.mapRingHom (algebraMap E M))), fun u v huv ↦ ?_⟩
    have huvM : p_E.map (algebraMap E M) = u.map (algebraMap E M) * v.map (algebraMap E M) := by
      rw [huv, Polynomial.map_mul]
    rw [hp_EM] at huvM
    rcases hpa_irr.isUnit_or_isUnit huvM with huM | hvM
    · left
      have hu0 : u ≠ 0 := fun h0 ↦ hp_E_monic.ne_zero (by rw [huv, h0, zero_mul])
      rw [Polynomial.isUnit_iff_degree_eq_zero] at huM ⊢
      rwa [Polynomial.degree_map_eq_of_injective (algebraMap E M).injective] at huM
    · right
      have hv0 : v ≠ 0 := fun h0 ↦ hp_E_monic.ne_zero (by rw [huv, h0, mul_zero])
      rw [Polynomial.isUnit_iff_degree_eq_zero] at hvM ⊢
      rwa [Polynomial.degree_map_eq_of_injective (algebraMap E M).injective] at hvM
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    have hdeg0 : p_E.degree = 0 := by
      rw [Polynomial.degree_eq_natDegree hp_E_monic.ne_zero, hp_E_deg, hd_eq]; rfl
    exact hp_E_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg0)
  have hdeg_pos : (p_E.map (algebraMap E Ω)).degree ≠ 0 := by
    rw [hp_E_monic.degree_map, Polynomial.degree_eq_natDegree hp_E_monic.ne_zero, hp_E_deg]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (p_E.map (algebraMap E Ω)) hdeg_pos
  have hb_aevalE : Polynomial.aeval b p_E = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hb
  have hb_intE : _root_.IsIntegral E b := ⟨p_E, hp_E_monic, hb_aevalE⟩
  have hminE : minpoly E b = p_E :=
    (minpoly.eq_of_irreducible_of_monic hp_E_irr hb_aevalE hp_E_monic).symm
  let L : IntermediateField E Ω := E⟮b⟯
  have hL_fin : FiniteDimensional E L := IntermediateField.adjoin.finiteDimensional hb_intE
  have hL_rank : Module.finrank E L = d := by
    rw [IntermediateField.adjoin.finrank hb_intE, hminE, hp_E_deg]
  -- Compute `[M ⊔ L : E] = [M : E] * d` via `M⟮b⟯`
  let p_M : Polynomial M := F_M.map (Polynomial.evalRingHom (algebraMap ℚ M a))
  have hp_M_monic : p_M.Monic := hF_M_monic.map _
  have hp_M_deg : p_M.natDegree = d := by
    dsimp only [p_M]
    rw [← hp_EM, hp_E_monic.natDegree_map, hp_E_deg]
  have hb_aevalM : Polynomial.aeval (R := M) b p_M = 0 := by
    dsimp only [p_M]
    rw [← hp_EM, Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap M Ω).comp (algebraMap E M) = algebraMap E Ω :=
      (IsScalarTower.algebraMap_eq E M Ω).symm
    rw [hcomp, ← Polynomial.aeval_def]
    exact hb_aevalE
  have hb_intM : _root_.IsIntegral M b := ⟨p_M, hp_M_monic, hb_aevalM⟩
  have hminM : minpoly M b = p_M :=
    (minpoly.eq_of_irreducible_of_monic hpa_irr hb_aevalM hp_M_monic).symm
  have hMb_fin : FiniteDimensional M ↥(M⟮b⟯ : IntermediateField M Ω) :=
    IntermediateField.adjoin.finiteDimensional hb_intM
  have hMb_rank : Module.finrank M ↥(M⟮b⟯ : IntermediateField M Ω) = d := by
    rw [IntermediateField.adjoin.finrank hb_intM, hminM, hp_M_deg]
  have hsup_eq : M ⊔ L = (M⟮b⟯ : IntermediateField M Ω).restrictScalars E := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro x hx
        exact IntermediateField.algebraMap_mem (M⟮b⟯ : IntermediateField M Ω) ⟨x, hx⟩
      · exact IntermediateField.adjoin_simple_le_iff.mpr
          (IntermediateField.mem_adjoin_simple_self M b)
    · intro x hx
      let S : IntermediateField M Ω :=
        { (M ⊔ L).toSubfield with
          algebraMap_mem' := fun m ↦ (le_sup_left : M ≤ M ⊔ L) m.property }
      have hle : (M⟮b⟯ : IntermediateField M Ω) ≤ S :=
        IntermediateField.adjoin_simple_le_iff.mpr
          ((le_sup_right : L ≤ M ⊔ L) (IntermediateField.mem_adjoin_simple_self E b))
      exact hle hx
  have hsup_fin : FiniteDimensional E ↥(M ⊔ L) := by
    rw [hsup_eq]
    exact Module.Finite.trans (R := E) ↥M ↥(M⟮b⟯ : IntermediateField M Ω)
  have hsup_rank : Module.finrank E ↥(M ⊔ L) = Module.finrank E M * d := by
    rw [hsup_eq]
    change Module.finrank E ↥(M⟮b⟯ : IntermediateField M Ω) = Module.finrank E M * d
    let _ : Module.Free E ↥M := Module.Free.of_divisionRing E ↥M
    let _ : Module.Free ↥M ↥(M⟮b⟯ : IntermediateField M Ω) :=
      Module.Free.of_divisionRing ↥M ↥(M⟮b⟯ : IntermediateField M Ω)
    rw [← Module.finrank_mul_finrank E ↥M ↥(M⟮b⟯ : IntermediateField M Ω), hMb_rank]
  -- Lift `(a_L, b_L)` to an `L`-rational point of `C`
  have hQa_E : Polynomial.aeval a_E Q ≠ 0 := by
    intro h0
    apply hQa
    have h1 : algebraMap E M (Polynomial.aeval a_E Q) = 0 := by rw [h0, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ← Polynomial.eval_map, ha_EM] at h1
    have hcomp : (algebraMap E M).comp (algebraMap K E) = algebraMap K M := rfl
    rw [hcomp] at h1
    exact h1
  let a_L : L := algebraMap E L a_E
  let b_L : L := ⟨b, IntermediateField.mem_adjoin_simple_self E b⟩
  have hQa_L : Polynomial.aeval a_L Q ≠ 0 := by
    intro h0
    apply hQa_E
    apply (algebraMap E L).injective
    rw [map_zero, ← h0, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    exact (IsScalarTower.algebraMap_eq K E L).symm
  have hFab_L : (F.map (Polynomial.aeval a_L).toRingHom).eval b_L = 0 := by
    apply Subtype.ext
    change algebraMap L Ω ((F.map (Polynomial.aeval a_L).toRingHom).eval b_L) = 0
    rw [Polynomial.eval_map, Polynomial.hom_eval₂]
    have hcomp : ((algebraMap L Ω).comp (Polynomial.aeval (R := K) a_L).toRingHom) =
        (algebraMap E Ω).comp (Polynomial.aeval (R := K) a_E).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply K E L r, ← IsScalarTower.algebraMap_apply E L Ω]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
        exact (IsScalarTower.algebraMap_apply E L Ω a_E).symm
    rw [hcomp, ← Polynomial.eval₂_map]
    exact hb_aevalE
  exact ⟨L, hL_fin, hL_rank, hsup_fin, hsup_rank, hLift a_L b_L hQa_L hFab_L⟩

end SpecializationProof

/-- **Linearly Disjoint Curve Specializations via Hilbert's Irreducibility Theorem**
(M. D. Fried and M. Jarden, *Field Arithmetic*, 3rd ed., Ergebnisse der Mathematik und ihrer
Grenzgebiete 3. Folge, Vol. 11, Springer, 2008, Lemma 16.2.6 & Theorem 13.4.2): let `E` be a
number field containing a base field `K`, let `Ω` be an algebraically closed field extending `E`,
and let `π : C ⟶ projectiveLineCurve K` be a Galois cover with `C` geometrically integral over
`K`. Then there exists a sequence `L_seq : ℕ → IntermediateField E Ω` of finite extensions of `E`
in `Ω`, all of degree `[L_seq i : E] = degree π`, such that every finite subfamily
`(L_seq i)_{i∈S}` is jointly linearly disjoint over `E` and `C` admits an `L_seq i`-rational point
for every `i`. -/
theorem exists_linearDisjoint_specializations_of_galoisCover
    {K E Ω : Type u} [Field K] [Field E] [NumberField E] [Algebra K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω] [IsAlgClosed Ω]
    (C : RegularProperCurveCat K)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))]
    (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K)
    (hπ : π.IsGaloisCover) :
    ∃ L_seq : ℕ → IntermediateField E Ω,
      (∀ i : ℕ, FiniteDimensional E (L_seq i) ∧
        Module.finrank E (L_seq i) = PaperLib.AlgebraicGeometry.Curves.Hom.degree π) ∧
      (∀ S : Finset ℕ, IntermediateField.IsLinearDisjointFamily (fun i : S ↦ L_seq i.val)) ∧
      (∀ i : ℕ, Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint (L_seq i))) := by
  obtain ⟨F, Q, hF_monic, hF_deg, hQ, hF_geom, hLift⟩ :=
    PaperLib.FieldTheory.Galois.exists_bivariate_model_of_geometricallyIntegral_cover
      C π hπ.isSeparable
  let d : ℕ := PaperLib.AlgebraicGeometry.Curves.Hom.degree π
  -- Construct prefixes `PrefixSpec C d n` recursively via `Fin.snoc`
  let step : ∀ n : ℕ, PrefixSpec (E := E) (Ω := Ω) C d n →
      PrefixSpec (E := E) (Ω := Ω) C d (n + 1) := fun n P ↦
    let _ : FiniteDimensional E ↥(⨆ i, P.fields i) := P.supFin
    let hnext := exists_next_specialization C hF_monic hF_deg hQ hF_geom hLift (⨆ i, P.fields i)
    let L : IntermediateField E Ω := Classical.choose hnext
    let hL := Classical.choose_spec hnext
    have hsup_snoc : (⨆ j : Fin (n + 1), Fin.snoc P.fields L j) = (⨆ i, P.fields i) ⊔ L := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun j ↦ ?_
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [Fin.snoc_last]; exact le_sup_right
        · rw [Fin.snoc_castSucc]; exact le_trans (le_iSup P.fields i) le_sup_left
      · refine sup_le (iSup_le fun i ↦ ?_) ?_
        · simpa [Fin.snoc_castSucc] using
            le_iSup (fun j : Fin (n + 1) ↦ Fin.snoc P.fields L j) i.castSucc
        · simpa [Fin.snoc_last] using
            le_iSup (fun j : Fin (n + 1) ↦ Fin.snoc P.fields L j) (Fin.last n)
    { fields := Fin.snoc P.fields L
      fin := fun j ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hL.1)
        (fun i ↦ by rw [Fin.snoc_castSucc]; exact P.fin i) j
      rank := fun j ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hL.2.1)
        (fun i ↦ by rw [Fin.snoc_castSucc]; exact P.rank i) j
      supFin := by rw [hsup_snoc]; exact hL.2.2.1
      supRank := by rw [hsup_snoc, hL.2.2.2.1, P.supRank, pow_succ]
      pts := fun j ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hL.2.2.2.2)
        (fun i ↦ by rw [Fin.snoc_castSucc]; exact P.pts i) j }
  let base : PrefixSpec (E := E) (Ω := Ω) C d 0 :=
    { fields := Fin.elim0
      fin := fun i ↦ Fin.elim0 i
      rank := fun i ↦ Fin.elim0 i
      supFin := by
        have hbot : (⨆ i : Fin 0, (Fin.elim0 i : IntermediateField E Ω)) = ⊥ := by simp
        rw [hbot]; infer_instance
      supRank := by
        have hbot : (⨆ i : Fin 0, (Fin.elim0 i : IntermediateField E Ω)) = ⊥ := by simp
        rw [hbot, IntermediateField.finrank_bot, pow_zero]
      pts := fun i ↦ Fin.elim0 i }
  let pref : ∀ n : ℕ, PrefixSpec (E := E) (Ω := Ω) C d n := Nat.rec base step
  have hcoh : ∀ (n : ℕ) (i : Fin n), (pref (n + 1)).fields i.castSucc = (pref n).fields i :=
    fun n i ↦ by
      change Fin.snoc (α := fun _ ↦ IntermediateField E Ω) (pref n).fields _ i.castSucc =
        (pref n).fields i
      exact Fin.snoc_castSucc _ _ i
  have hcoh_le : ∀ (m : ℕ) (i : ℕ) (hi : i < m),
      (pref m).fields ⟨i, hi⟩ = (pref (i + 1)).fields (Fin.last i) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      by_cases him : i = m
      · subst him; rfl
      · have hi' : i < m := by omega
        have h1 : (⟨i, hi⟩ : Fin (m + 1)) = (⟨i, hi'⟩ : Fin m).castSucc := rfl
        rw [h1, hcoh m ⟨i, hi'⟩, ih i hi']
  let L_seq : ℕ → IntermediateField E Ω := fun i ↦ (pref (i + 1)).fields (Fin.last i)
  refine ⟨L_seq, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(pref (i + 1)).fin (Fin.last i), (pref (i + 1)).rank (Fin.last i)⟩
  · intro S
    classical
    let N : ℕ := S.sup id + 1
    have hlt : ∀ x ∈ S, x < N := fun x hx ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
    have hEq_pref : (fun j : Fin N ↦ L_seq j.val) = (pref N).fields := by
      funext j
      exact (hcoh_le N j.val j.isLt).symm
    have hN_disj : IntermediateField.IsLinearDisjointFamily (fun j : Fin N ↦ L_seq j.val) := by
      rw [hEq_pref]
      have _ : ∀ j : Fin N, FiniteDimensional E ((pref N).fields j) := (pref N).fin
      rw [IntermediateField.isLinearDisjointFamily_iff_finrank_iSup_eq_prod, (pref N).supRank]
      simp [(pref N).rank]
    -- Restrict joint linear disjointness from `Fin N` to `S` by padding outside `S` with `{1}`
    intro κ v hv
    let κ' : Fin N → Type u := fun j ↦ if h : j.val ∈ S then κ ⟨j.val, h⟩ else PUnit
    let v' : ∀ j : Fin N, κ' j → L_seq j.val := fun j ↦
      if h : j.val ∈ S then
        fun x ↦ v ⟨j.val, h⟩ (cast (by simp [κ', h]) x)
      else
        fun _ ↦ (1 : L_seq j.val)
    have hv' : ∀ j : Fin N, LinearIndependent E (v' j) := fun j ↦ by
      by_cases hj : j.val ∈ S
      · have hveq : v' j = fun x ↦ v ⟨j.val, hj⟩ (cast (by simp [κ', hj]) x) := by
          funext x; simp [v', hj]
        rw [hveq]
        refine (hv ⟨j.val, hj⟩).comp (fun x : κ' j ↦ cast (by simp [κ', hj]) x) ?_
        exact (Equiv.cast (by simp [κ', hj])).injective
      · have hveq : v' j = fun _ ↦ (1 : L_seq j.val) := by funext x; simp [v', hj]
        rw [hveq]
        have hκ' : κ' j = PUnit := by simp [κ', hj]
        have hsub : Unique (κ' j) := hκ' ▸ inferInstance
        refine Fintype.linearIndependent_iff.mpr fun g hg x ↦ ?_
        have hsum : ∑ i : κ' j, g i • (1 : L_seq j.val) = g default • (1 : L_seq j.val) := by
          rw [Fintype.sum_unique]
        rw [hsum, Algebra.smul_def, mul_one] at hg
        have hg0 : g default = 0 :=
          (algebraMap E (L_seq j.val)).injective (hg.trans (map_zero _).symm)
        rw [Unique.eq_default x, hg0]
    have hli := hN_disj v' hv'
    let emb : (∀ i : S, κ i) → (∀ j : Fin N, κ' j) := fun f j ↦
      if h : j.val ∈ S then cast (by simp [κ', h]) (f ⟨j.val, h⟩) else cast
          (by simp [κ', h]) PUnit.unit
    have hemb_inj : Function.Injective emb := by
      intro f₁ f₂ hf
      ext ⟨x, hx⟩
      have hj := congrFun hf ⟨x, hlt x hx⟩
      simp only [emb, hx, dite_true] at hj
      exact (Equiv.cast (by simp [κ', hx])).injective hj
    have hcomp :
        (fun f : ∀ i : S, κ i ↦ ∏ i : S, ((v i (f i) : L_seq i.val) : Ω)) =
        (fun g : ∀ j : Fin N, κ' j ↦ ∏ j : Fin N, ((v' j (g j) : L_seq j.val) : Ω)) ∘ emb := by
      ext f
      simp only [Function.comp_apply]
      let T : Finset (Fin N) := S.attach.image fun i ↦ ⟨i.val, hlt i.val i.property⟩
      have hprod_sub : ∏ j : Fin N, ((v' j (emb f j) : L_seq j.val) : Ω) =
          ∏ j ∈ T, ((v' j (emb f j) : L_seq j.val) : Ω) := by
        rw [← Finset.prod_subset (Finset.subset_univ T)]
        intro j _ hjT
        have hjS : j.val ∉ S := fun hjS ↦ hjT (Finset.mem_image.mpr
          ⟨⟨j.val, hjS⟩, Finset.mem_attach S _, Fin.ext rfl⟩)
        simp [v', hjS]
      rw [hprod_sub, Finset.prod_image]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hiS : i.val ∈ S := i.property
        simp only [v', emb, hiS, dite_true, cast_cast, cast_eq]
      · intro i₁ _ i₂ _ h12
        exact Subtype.ext (congrArg Fin.val h12)
    rw [hcomp]
    exact hli.comp emb hemb_inj
  · intro i
    exact (pref (i + 1)).pts (Fin.last i)

/-- Pairwise linearly disjoint curve specializations over a number field `E` containing `K`,
deduced from `exists_linearDisjoint_specializations_of_galoisCover` on two-element subsets. -/
theorem exists_pairwise_linearDisjoint_specializations_of_galoisCover
    {K E Ω : Type u} [Field K] [Field E] [NumberField E] [Algebra K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω] [IsAlgClosed Ω]
    (C : RegularProperCurveCat K)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))]
    (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K)
    (hπ : π.IsGaloisCover) :
    ∃ L_seq : ℕ → IntermediateField E Ω,
      (∀ i : ℕ, FiniteDimensional E (L_seq i) ∧
        Module.finrank E (L_seq i) = PaperLib.AlgebraicGeometry.Curves.Hom.degree π) ∧
      Pairwise (fun i j ↦ (L_seq i).LinearDisjoint (L_seq j)) ∧
      (∀ i : ℕ, Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint (L_seq i))) := by
  obtain ⟨L_seq, hdeg, hjoint, hpts⟩ :=
    exists_linearDisjoint_specializations_of_galoisCover (E := E) (Ω := Ω) C π hπ
  exact ⟨L_seq, hdeg, IntermediateField.pairwise_linearDisjoint_of_forall_finset hjoint, hpts⟩

/-- Specialization of `exists_linearDisjoint_specializations_of_galoisCover` when the curve `C` is
defined directly over the number field `E` (`K = E`). -/
theorem exists_linearDisjoint_specializations_of_galoisCover_self
    {E Ω : Type u} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]
    (C : RegularProperCurveCat E)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of E))]
    (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve E)
    (hπ : π.IsGaloisCover) :
    ∃ L_seq : ℕ → IntermediateField E Ω,
      (∀ i : ℕ, FiniteDimensional E (L_seq i) ∧
        Module.finrank E (L_seq i) = PaperLib.AlgebraicGeometry.Curves.Hom.degree π) ∧
      (∀ S : Finset ℕ, IntermediateField.IsLinearDisjointFamily (fun i : S ↦ L_seq i.val)) ∧
      (∀ i : ℕ, Nonempty ((C.toScheme ↘ Spec (.of E)).RationalPoint (L_seq i))) :=
  exists_linearDisjoint_specializations_of_galoisCover (K := E) (E := E) (Ω := Ω) C π hπ

/-- Pairwise linearly disjoint curve specializations when `C` is defined directly over the number
field `E`. -/
theorem exists_pairwise_linearDisjoint_specializations_of_galoisCover_self
    {E Ω : Type u} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]
    (C : RegularProperCurveCat E)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of E))]
    (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve E)
    (hπ : π.IsGaloisCover) :
    ∃ L_seq : ℕ → IntermediateField E Ω,
      (∀ i : ℕ, FiniteDimensional E (L_seq i) ∧
        Module.finrank E (L_seq i) = PaperLib.AlgebraicGeometry.Curves.Hom.degree π) ∧
      Pairwise (fun i j ↦ (L_seq i).LinearDisjoint (L_seq j)) ∧
      (∀ i : ℕ, Nonempty ((C.toScheme ↘ Spec (.of E)).RationalPoint (L_seq i))) :=
  exists_pairwise_linearDisjoint_specializations_of_galoisCover (K := E) (E := E) (Ω := Ω) C π hπ

/-! ### 3. Degree-one base case and `[NumberField E]` sharpness under standard Lean axioms -/

/-- **Unconditional degree-one base case** (proved 100% under standard Lean axioms): whenever
`π : C ⟶ projectiveLineCurve K` has `degree π = 1`, the constant sequence
`L_seq := fun _ ↦ (⊥ : IntermediateField E Ω)` satisfies all three conclusions of
`exists_linearDisjoint_specializations_of_galoisCover` over *any* field tower `K → E → Ω`. -/
theorem exists_linearDisjoint_specializations_of_degree_eq_one
    {K E Ω : Type u} [Field K] [Field E] [Algebra K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω]
    (C : RegularProperCurveCat K)
    (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K)
    (hdeg : PaperLib.AlgebraicGeometry.Curves.Hom.degree π = 1) :
    ∃ L_seq : ℕ → IntermediateField E Ω,
      (∀ i : ℕ, FiniteDimensional E (L_seq i) ∧
        Module.finrank E (L_seq i) = PaperLib.AlgebraicGeometry.Curves.Hom.degree π) ∧
      (∀ S : Finset ℕ, IntermediateField.IsLinearDisjointFamily (fun i : S ↦ L_seq i.val)) ∧
      (∀ i : ℕ, Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint (L_seq i))) :=
  ⟨fun _ ↦ (⊥ : IntermediateField E Ω),
    fun _ ↦ ⟨inferInstance, (IntermediateField.finrank_bot (F := E) (E := Ω)).trans hdeg.symm⟩,
    fun _ ↦ IntermediateField.isLinearDisjointFamily_bot,
    fun _ ↦ nonempty_rationalPoint_of_degree_eq_one (↥(⊥ : IntermediateField E Ω)) π hdeg⟩

/-- **General sharpness of `[NumberField E]`**: over any algebraically closed field `E` (for
instance `E = AlgebraicClosure ℚ`), for any field `K`, no cover `π : C ⟶ projectiveLineCurve K`
with `2 ≤ degree π` can admit even a single finite extension `L : IntermediateField E Ω` of degree
`degree π`. -/
theorem not_exists_specializations_of_isAlgClosed_of_two_le_degree
    {K E Ω : Type u} [Field K] [Field E] [IsAlgClosed E]
    [Field Ω] [Algebra E Ω]
    {C : RegularProperCurveCat K}
    (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K)
    (hdeg : 2 ≤ PaperLib.AlgebraicGeometry.Curves.Hom.degree π) :
    ¬ ∃ L_seq : ℕ → IntermediateField E Ω,
      ∀ i : ℕ, FiniteDimensional E (L_seq i) ∧
        Module.finrank E (L_seq i) = PaperLib.AlgebraicGeometry.Curves.Hom.degree π := by
  rintro ⟨L_seq, hL⟩
  obtain ⟨hfin, hrk⟩ := hL 0
  have h1 : Module.finrank E (L_seq 0) = 1 := IntermediateField.finrank_eq_one_of_isAlgClosed _
  omega

/-- **Concrete sharpness of `[NumberField E]`** in
`exists_linearDisjoint_specializations_of_galoisCover` (proved 100% under standard Lean axioms):
for `K = ℚ`, the characteristic-zero algebraically closed extension `E = Ω = AlgebraicClosure ℚ`,
the geometrically integral curve `projectiveLineCurve ℚ`, and the explicit degree-`2` Galois cover
`projectiveLineDoubleCover ℚ`, the conclusion of
`exists_linearDisjoint_specializations_of_galoisCover` fails. -/
theorem not_exists_linearDisjoint_specializations_projectiveLineDoubleCover :
    let E := AlgebraicClosure ℚ
    (projectiveLineDoubleCover ℚ).IsGaloisCover ∧
    GeometricallyIntegral
      ((PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).toScheme ↘ Spec (.of ℚ)) ∧
    ¬ ∃ L_seq : ℕ → IntermediateField E E,
      (∀ i : ℕ, FiniteDimensional E (L_seq i) ∧
        Module.finrank E (L_seq i) =
          PaperLib.AlgebraicGeometry.Curves.Hom.degree (projectiveLineDoubleCover ℚ)) ∧
      (∀ S : Finset ℕ, IntermediateField.IsLinearDisjointFamily (fun i : S ↦ L_seq i.val)) ∧
      (∀ i : ℕ, Nonempty
        (((PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).toScheme ↘
          Spec (.of ℚ)).RationalPoint (L_seq i))) := by
  refine ⟨isGaloisCover_projectiveLineDoubleCover ℚ,
    geometricallyIntegral_projectiveLineCurve ℚ, ?_⟩
  rintro ⟨L_seq, hdeg, -, -⟩
  exact not_exists_specializations_of_isAlgClosed_of_two_le_degree
    (E := AlgebraicClosure ℚ) (Ω := AlgebraicClosure ℚ) (projectiveLineDoubleCover ℚ)
    (by rw [degree_projectiveLineDoubleCover]) ⟨L_seq, hdeg⟩

end AlgebraicGeometry
