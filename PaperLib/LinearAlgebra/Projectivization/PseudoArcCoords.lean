module

public import PaperLib.FieldTheory.Finite.TraceAdjointEquiv
public import PaperLib.LinearAlgebra.Projectivization.PlanarConic
public import PaperLib.LinearAlgebra.Projectivization.PseudoArc

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Coordinate Normalization and Trace-Adjoint Geometry of Pseudo-Arcs

This module develops the general-degree linear-algebraic and trace-duality machinery for
pseudo-arcs of parameter `k = 3` whose projective projection from one member lies in a
Desarguesian spread, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Conjugated left multiplication and trace-adjoint automorphisms**:
   for an `F`-linear isomorphism `φ : E ≃ₗ[F] W`, `PaperLib.LinearMap.conjLmulAlgHom φ`
   embeds `E` as an `F`-subalgebra of `Module.End F W`; over a finite field extension `E / F`,
   left multiplication is trace self-adjoint (`PaperLib.LinearMap.traceAdjoint_lmul`), the trace
   adjoint preserves injectivity (`PaperLib.LinearMap.traceAdjoint_injective`), every `F`-linear
   automorphism `φ : E ≃ₗ[F] E` has a trace-adjoint automorphism
   `PaperLib.LinearMap.traceAdjointEquiv φ` with inverse `(φ⁻¹)*`, and
   `PaperLib.LinearMap.traceAdjoint_conjLmulAlgHom` computes `(conjLmulAlgHom φ α)*`.
2. **General-degree Desarguesian spread algebra embedding on `W × W`**:
   `PaperLib.Projectivization.exists_linearEquiv_algHom_of_subsetDesarguesianSpread_prod` proves
   that whenever a Desarguesian spread of `W × W` modeled on `E^2` (`[FiniteDimensional F E]`,
   `Module.finrank F W = Module.finrank F E`) contains `W × {0}`, `{0} × W`, the diagonal, and
   the graphs `{(U r w, w)}`, there exists `φ : E ≃ₗ[F] W` with every `U r` in the range of
   `PaperLib.LinearMap.conjLmulAlgHom φ`.
3. **Coordinate normalization and trace-adjoint planar arc**:
   `PaperLib.Projectivization.exists_normalized_pseudoArc_coords` normalizes a parameter-`3`
   pseudo-arc `π : ι → Submodule F V` (`4 ≤ Fintype.card ι`) with a Desarguesian projection in
   coordinates `Φ : (Fin 3 → E) ≃ₗ[F] V`, scalar slopes `c : ι → E`, and `F`-linear maps
   `f : ι → (E →ₗ[F] E)`; `PaperLib.Projectivization.traceAdjoint_injectivity_props` proves the
   resulting injectivity properties of `f` and its trace adjoint `g i := (f i).traceAdjoint`; and
   `PaperLib.Projectivization.planarArc_of_traceAdjoint` constructs the associated planar arc of
   cardinality `Fintype.card ι` in `ℙ E (Fin 3 → E)`.

## Main definitions

* `PaperLib.LinearMap.conjLmulAlgHom`: the `F`-algebra homomorphism `E →ₐ[F] Module.End F W`
  conjugating `Algebra.lmul F E` by `φ : E ≃ₗ[F] W`.
* `PaperLib.LinearMap.traceAdjointEquiv`: the trace-adjoint `F`-linear automorphism
  `E ≃ₗ[F] E` of `φ : E ≃ₗ[F] E`, with inverse `traceAdjointEquiv φ.symm`.

## Main results

* `PaperLib.LinearMap.conjLmulAlgHom_apply`, `PaperLib.LinearMap.traceAdjointEquiv_apply`,
  `PaperLib.LinearMap.traceAdjointEquiv_symm`.
* `PaperLib.LinearMap.traceAdjoint_lmul`, `PaperLib.LinearMap.traceAdjoint_injective`,
  `PaperLib.LinearMap.traceAdjoint_conjLmulAlgHom`.
* `PaperLib.Projectivization.exists_linearEquiv_algHom_of_subsetDesarguesianSpread_prod`.
* `PaperLib.Projectivization.exists_normalized_pseudoArc_coords`.
* `PaperLib.Projectivization.traceAdjoint_injectivity_props`,
  `PaperLib.Projectivization.planarArc_of_traceAdjoint`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Ch. 2.
* O. Polverino, *Linear sets in finite projective spaces*, Discrete Math. **310** (2010),
  3096–3107.
* Sam Adriaensen, Simeon Ball, *On additive MDS codes with linear projections*, arXiv:2209.09767
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open _root_.LinearMap Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### 1. Conjugated Multiplication and Trace-Adjoint Helpers -/

namespace LinearMap

section ConjLmulTraceAdjoint

/-- Conjugation of left multiplication on `E` along an `F`-linear isomorphism `φ : E ≃ₗ[F] W`,
giving an `F`-algebra homomorphism `E →ₐ[F] Module.End F W`. -/
@[expose]
def conjLmulAlgHom {F E W : Type*} [CommSemiring F] [Semiring E] [Algebra F E]
    [AddCommMonoid W] [Module F W] (φ : E ≃ₗ[F] W) : E →ₐ[F] Module.End F W where
  toFun α := φ.toLinearMap.comp ((Algebra.lmul F E α).comp φ.symm.toLinearMap)
  map_one' := by ext w; simp
  map_mul' α β := by ext w; simp [Algebra.coe_lmul_eq_mul, mul_assoc]
  map_zero' := by ext w; simp
  map_add' α β := by ext w; simp [Algebra.coe_lmul_eq_mul]
  commutes' c := by
    ext w
    change φ (algebraMap F E c * φ.symm w) = c • w
    rw [← Algebra.smul_def, map_smul, φ.apply_symm_apply]

/-- Pointwise evaluation of `PaperLib.LinearMap.conjLmulAlgHom`. -/
@[simp]
theorem conjLmulAlgHom_apply {F E W : Type*} [CommSemiring F] [Semiring E] [Algebra F E]
    [AddCommMonoid W] [Module F W] (φ : E ≃ₗ[F] W) (α : E) (w : W) :
    conjLmulAlgHom φ α w = φ (α * φ.symm w) := rfl

/-- Left multiplication by `a : E` is self-adjoint with respect to `Algebra.trace F E`. -/
theorem traceAdjoint_lmul {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] (a : E) :
    (Algebra.lmul F E a).traceAdjoint = Algebra.lmul F E a := by
  refine (eq_traceAdjoint_iff.mpr fun x y ↦ ?_).symm
  simp only [Algebra.coe_lmul_eq_mul, mul_apply']
  congr 1
  ring

/-- Over a finite field extension `E / F`, the trace adjoint of an injective `F`-linear
endomorphism is injective. -/
theorem traceAdjoint_injective {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {f : E →ₗ[F] E} (hf : Function.Injective f) : Function.Injective f.traceAdjoint := by
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hf
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hdual : FiniteField.traceDualEquiv F E y = 0 := by
    ext z
    obtain ⟨x, rfl⟩ := hsurj z
    rw [FiniteField.traceDualEquiv_apply, mul_comm y (f x), ← trace_mul_traceAdjoint, hy, mul_zero,
      map_zero]
    simp
  exact (map_eq_zero_iff _ (FiniteField.traceDualEquiv F E).injective).mp hdual

/-- For a finite field extension `E / F`, the trace adjoint of an `F`-linear automorphism
`φ : E ≃ₗ[F] E`, packaged as an `F`-linear automorphism with inverse `traceAdjointEquiv φ.symm`. -/
@[expose]
noncomputable def traceAdjointEquiv {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (φ : E ≃ₗ[F] E) : E ≃ₗ[F] E where
  toLinearMap := φ.toLinearMap.traceAdjoint
  invFun := φ.symm.toLinearMap.traceAdjoint
  left_inv x := by
    change (φ.symm.toLinearMap.traceAdjoint.comp φ.toLinearMap.traceAdjoint) x = x
    rw [← traceAdjoint_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, traceAdjoint_id, id_apply]
  right_inv x := by
    change (φ.toLinearMap.traceAdjoint.comp φ.symm.toLinearMap.traceAdjoint) x = x
    rw [← traceAdjoint_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, traceAdjoint_id, id_apply]

/-- Pointwise evaluation of `PaperLib.LinearMap.traceAdjointEquiv`. -/
@[simp]
theorem traceAdjointEquiv_apply {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (φ : E ≃ₗ[F] E) (x : E) :
    traceAdjointEquiv φ x = φ.toLinearMap.traceAdjoint x := rfl

/-- The inverse of the trace-adjoint automorphism `φ*` is `(φ⁻¹)*`. -/
@[simp]
theorem traceAdjointEquiv_symm {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (φ : E ≃ₗ[F] E) :
    (traceAdjointEquiv φ).symm = traceAdjointEquiv φ.symm := rfl

/-- The trace adjoint of a conjugated multiplication map satisfies
`(conjLmulAlgHom φ α)* = conjLmulAlgHom (traceAdjointEquiv φ.symm) α`. -/
theorem traceAdjoint_conjLmulAlgHom {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (φ : E ≃ₗ[F] E) (α : E) :
    (conjLmulAlgHom φ α).traceAdjoint = conjLmulAlgHom (traceAdjointEquiv φ.symm) α := by
  have h : (conjLmulAlgHom φ α : E →ₗ[F] E) =
      φ.toLinearMap.comp ((Algebra.lmul F E α).comp φ.symm.toLinearMap) := rfl
  rw [h, traceAdjoint_comp, traceAdjoint_comp, traceAdjoint_lmul]
  ext x
  simp [conjLmulAlgHom_apply]

end ConjLmulTraceAdjoint

end LinearMap

/-! ### 2. General-Degree Desarguesian Spread Algebra Embedding on a Product -/

namespace Projectivization

section ProductSpreadAlgHom

/-- **General-degree Desarguesian spread algebra embedding on a product**: if a Desarguesian
spread of `W × W` modeled on `Fin 2 → E` (`[FiniteDimensional F E]`, `dim_F W = dim_F E`)
contains `W × {0}`, `{0} × W`, the diagonal `{(w, w)}`, and the graphs `{(U r w, w)}` of a family
of endomorphisms `U : R → Module.End F W`, then there exists an `F`-linear isomorphism
`φ : E ≃ₗ[F] W` such that every `U r` lies in `Set.range (PaperLib.LinearMap.conjLmulAlgHom φ)`. -/
theorem exists_linearEquiv_algHom_of_subsetDesarguesianSpread_prod
    {F E W R : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [AddCommGroup W] [Module F W] (hW : Module.finrank F W = Module.finrank F E)
    (U : R → Module.End F W)
    (hS : ∃ S : Set (Submodule F (W × W)), IsDesarguesianSpread E 2 S ∧
      range (inl F W W) ∈ S ∧
      range (inr F W W) ∈ S ∧
      range (prod (1 : Module.End F W) 1 : W →ₗ[F] W × W) ∈ S ∧
      ∀ r : R, range (prod (U r) 1 : W →ₗ[F] W × W) ∈ S) :
    ∃ φ : E ≃ₗ[F] W, ∀ r : R, U r ∈ Set.range (PaperLib.LinearMap.conjLmulAlgHom φ) := by
  have : FiniteDimensional F W :=
    Module.finite_of_finrank_pos (by rw [hW]; exact Module.finrank_pos)
  obtain ⟨S, hSp, hinl, hinr, hdiag, hgraph⟩ := hS
  obtain ⟨e, rfl⟩ := (isDesarguesianSpread_iff E).mp hSp
  obtain ⟨U₀, hU₀, he₀⟩ := hinl
  obtain ⟨v₀, hv₀, rfl⟩ := mem_stdDesarguesianSpread.mp hU₀
  obtain ⟨U₁, hU₁, he₁⟩ := hinr
  obtain ⟨v₁, hv₁, rfl⟩ := mem_stdDesarguesianSpread.mp hU₁
  obtain ⟨U₂, hU₂, he₂⟩ := hdiag
  obtain ⟨v₂, hv₂, rfl⟩ := mem_stdDesarguesianSpread.mp hU₂
  have hli01 : LinearIndependent E ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hmem0 : e (c 0 • v₀) ∈ range (inl F W W) := by
      rw [← he₀]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ (c 0) (Submodule.subset_span rfl))
    have hmem1 : e (c 1 • v₁) ∈ range (inr F W W) := by
      rw [← he₁]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ (c 1) (Submodule.subset_span rfl))
    have hesum : e (c 0 • v₀) + e (c 1 • v₁) = 0 := by rw [← map_add, hsum, map_zero]
    obtain ⟨x, hx⟩ := hmem0; obtain ⟨y, hy⟩ := hmem1
    have hxy : (x, (0 : W)) + (0, y) = 0 := by
      rw [← hx, ← hy] at hesum; exact hesum
    have hx0 : x = 0 := by simpa using congrArg Prod.fst hxy
    have hy0 : y = 0 := by simpa using congrArg Prod.snd hxy
    have hc0 : c 0 = 0 :=
      (smul_eq_zero.mp (e.injective (by rw [← hx, hx0]; simp))).resolve_right hv₀
    have hc1 : c 1 = 0 :=
      (smul_eq_zero.mp (e.injective (by rw [← hy, hy0]; simp))).resolve_right hv₁
    intro i; fin_cases i <;> assumption
  let bE : Module.Basis (Fin 2) E (Fin 2 → E) :=
    basisOfLinearIndependentOfCardEqFinrank hli01 (by simp)
  have hb0 : bE 0 = v₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli01 _) 0
  have hb1 : bE 1 = v₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli01 _) 1
  let a : E := bE.repr v₂ 0
  let b : E := bE.repr v₂ 1
  have hv₂_eq : a • v₀ + b • v₁ = v₂ := by
    have := bE.sum_repr v₂; rw [Fin.sum_univ_two, hb0, hb1] at this; exact this
  have ha0 : a ≠ 0 := by
    intro ha; rw [ha, zero_smul, zero_add] at hv₂_eq
    have hmem : e v₂ ∈ range (inr F W W) := by
      rw [← he₁, ← hv₂_eq]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ b (Submodule.subset_span rfl))
    have hmemd : e v₂ ∈ range (prod (1 : Module.End F W) 1 : W →ₗ[F] W × W) := by
      rw [← he₂]; exact Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    obtain ⟨y, hy⟩ := hmem; obtain ⟨z, hz⟩ := hmemd
    have hz0 : z = 0 := congrArg Prod.fst (hz.trans hy.symm)
    exact hv₂ (e.injective (by rw [← hz, hz0]; simp))
  have hb0' : b ≠ 0 := by
    intro hb'; rw [hb', zero_smul, add_zero] at hv₂_eq
    have hmem : e v₂ ∈ range (inl F W W) := by
      rw [← he₀, ← hv₂_eq]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ a (Submodule.subset_span rfl))
    have hmemd : e v₂ ∈ range (prod (1 : Module.End F W) 1 : W →ₗ[F] W × W) := by
      rw [← he₂]; exact Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    obtain ⟨x, hx⟩ := hmem; obtain ⟨z, hz⟩ := hmemd
    have hz0 : z = 0 := congrArg Prod.snd (hz.trans hx.symm)
    exact hv₂ (e.injective (by rw [← hz, hz0]; simp))
  let g_lin : (Fin 2 → E) →ₗ[E] (Fin 2 → E) :=
    { toFun := fun x ↦ x 0 • (a • v₀) + x 1 • (b • v₁)
      map_add' := fun x y ↦ by simp [add_smul]; abel
      map_smul' := fun c x ↦ by simp [smul_add, mul_smul] }
  have hg_inj : Function.Injective g_lin := (injective_iff_map_eq_zero g_lin).mpr fun x hx ↦ by
    have hlin : (x 0 * a) • v₀ + (x 1 * b) • v₁ = 0 := by simpa [g_lin, mul_smul] using hx
    have hsum := Fintype.linearIndependent_iff.mp hli01 ![x 0 * a, x 1 * b]
      (by simpa [Fin.sum_univ_two] using hlin)
    ext i; fin_cases i
    · exact (mul_eq_zero.mp (hsum 0)).resolve_right ha0
    · exact (mul_eq_zero.mp (hsum 1)).resolve_right hb0'
  let g : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) := LinearEquiv.ofBijective g_lin
    ⟨hg_inj, (injective_iff_surjective_of_finrank_eq_finrank rfl).mp hg_inj⟩
  let e' : (Fin 2 → E) ≃ₗ[F] (W × W) := (g.restrictScalars F).trans e
  have he'_inl : ∀ x : E, (e' ![x, 0]).2 = 0 := fun x ↦ by
    have hmem : e' ![x, 0] ∈ range (inl F W W) := by
      rw [← he₀]; refine Submodule.mem_map_of_mem ?_
      change g ![x, 0] ∈ Submodule.span E {v₀}
      have hgx : g ![x, 0] = (x * a) • v₀ := by
        change x • (a • v₀) + (0 : E) • (b • v₁) = (x * a) • v₀
        rw [zero_smul, add_zero, smul_smul]
      rw [hgx]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    obtain ⟨u, hu⟩ := hmem; simpa using congrArg Prod.snd hu.symm
  have he'_inr : ∀ y : E, (e' ![0, y]).1 = 0 := fun y ↦ by
    have hmem : e' ![0, y] ∈ range (inr F W W) := by
      rw [← he₁]; refine Submodule.mem_map_of_mem ?_
      change g ![0, y] ∈ Submodule.span E {v₁}
      have hgy : g ![0, y] = (y * b) • v₁ := by
        change (0 : E) • (a • v₀) + y • (b • v₁) = (y * b) • v₁
        rw [zero_smul, zero_add, smul_smul]
      rw [hgy]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    obtain ⟨u, hu⟩ := hmem; simpa using congrArg Prod.fst hu.symm
  have he'_diag : ∀ x : E, (e' ![x, x]).1 = (e' ![x, x]).2 := fun x ↦ by
    have hmem : e' ![x, x] ∈ range (prod (1 : Module.End F W) 1 : W →ₗ[F] W × W) := by
      rw [← he₂]; refine Submodule.mem_map_of_mem ?_
      change g ![x, x] ∈ Submodule.span E {v₂}
      have hgx : g ![x, x] = x • v₂ := by
        change x • (a • v₀) + x • (b • v₁) = x • v₂; rw [← smul_add, hv₂_eq]
      rw [hgx]; exact Submodule.smul_mem _ x (Submodule.subset_span rfl)
    obtain ⟨u, hu⟩ := hmem
    exact (congrArg Prod.fst hu).symm.trans (congrArg Prod.snd hu)
  let φ_lin : E →ₗ[F] W :=
    { toFun := fun x ↦ (e' ![x, 0]).1
      map_add' := fun x y ↦ by
        have h : (![x + y, 0] : Fin 2 → E) = ![x, 0] + ![y, 0] := by ext i; fin_cases i <;> simp
        rw [h, map_add]; rfl
      map_smul' := fun c x ↦ by
        have h : (![c • x, 0] : Fin 2 → E) = c • ![x, 0] := by ext i; fin_cases i <;> simp
        rw [h, map_smul]; rfl }
  have he'_eq : ∀ x y : E, e' ![x, y] = (φ_lin x, φ_lin y) := fun x y ↦ by
    have hxy : (![x, y] : Fin 2 → E) = ![x, 0] + ![0, y] := by ext i; fin_cases i <;> simp
    have hxx : (![y, y] : Fin 2 → E) = ![y, 0] + ![0, y] := by ext i; fin_cases i <;> simp
    have h2 : (e' ![0, y]).2 = φ_lin y := by
      have hd := he'_diag y; rw [hxx, map_add] at hd
      simp only [Prod.fst_add, Prod.snd_add, he'_inl, he'_inr, add_zero, zero_add] at hd
      exact hd.symm
    rw [hxy, map_add]
    exact Prod.ext (by simp [φ_lin, he'_inr]) (by simp [he'_inl, h2])
  have hφ_inj : Function.Injective φ_lin := (injective_iff_map_eq_zero φ_lin).mpr fun x hx ↦ by
    have h0 : e' ![x, 0] = 0 := by rw [he'_eq, hx, map_zero]; rfl
    simpa using congrFun (e'.injective (h0.trans (map_zero e').symm)) 0
  let φ : E ≃ₗ[F] W := LinearEquiv.ofBijective φ_lin
    ⟨hφ_inj, (injective_iff_surjective_of_finrank_eq_finrank hW.symm).mp hφ_inj⟩
  refine ⟨φ, fun r ↦ ?_⟩
  obtain ⟨Ur, hUr, her⟩ := hgraph r
  obtain ⟨vr, hvr, rfl⟩ := mem_stdDesarguesianSpread.mp hUr
  let wr : Fin 2 → E := g.symm vr
  have hwr0 : wr ≠ 0 := fun h ↦ hvr (by simpa [wr] using congrArg g h)
  have her' : ((Submodule.span E {wr}).restrictScalars F).map e'.toLinearMap =
      range (prod (U r) 1 : W →ₗ[F] W × W) := by
    rw [← her]; ext z
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨α, rfl⟩, hz⟩
      exact ⟨g (α • wr), ⟨α, by rw [map_smul, g.apply_symm_apply]⟩, hz⟩
    · rintro ⟨_, ⟨α, rfl⟩, hz⟩
      exact ⟨α • wr, ⟨α, rfl⟩, by
        change e (g (α • wr)) = z; rw [map_smul, g.apply_symm_apply]; exact hz⟩
  have hwr1 : wr 1 ≠ 0 := by
    intro h1
    have hwr_eq : wr = ![wr 0, 0] := by ext i; fin_cases i <;> simp [h1]
    have hmem : e' wr ∈ range (prod (U r) 1 : W →ₗ[F] W × W) := by
      rw [← her']; exact Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    obtain ⟨w, hw⟩ := hmem
    have h2 : w = 0 := by
      have := congrArg Prod.snd hw; rw [hwr_eq, he'_eq, map_zero] at this; exact this
    exact hwr0 (e'.injective (by rw [← hw, h2]; simp))
  refine ⟨wr 0 * (wr 1)⁻¹, ?_⟩
  ext w
  let z : E := φ.symm w
  have hvec : (z * (wr 1)⁻¹) • wr = ![wr 0 * (wr 1)⁻¹ * z, z] := by
    ext i; fin_cases i
    · change (z * (wr 1)⁻¹) * wr 0 = wr 0 * (wr 1)⁻¹ * z; ring
    · change (z * (wr 1)⁻¹) * wr 1 = z; rw [mul_assoc, inv_mul_cancel₀ hwr1, mul_one]
  have hmem : e' ![wr 0 * (wr 1)⁻¹ * z, z] ∈ range (prod (U r) 1 : W →ₗ[F] W × W) := by
    rw [← her', ← hvec]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  obtain ⟨u, hu⟩ := hmem
  rw [he'_eq] at hu
  have hu_eq : u = w := by
    have h2 := congrArg Prod.snd hu
    change u = φ z at h2
    rw [h2, φ.apply_symm_apply]
  have h1 := congrArg Prod.fst hu
  rw [hu_eq] at h1
  rw [PaperLib.LinearMap.conjLmulAlgHom_apply]
  exact h1.symm

end ProductSpreadAlgHom

/-! ### 3. Coordinate Normalization and Trace-Adjoint Planar Arc -/

section PseudoArcCoords

private lemma exists_notMem_finset {ι : Type*} [Fintype ι] (s : Finset ι)
    (hs : s.card < Fintype.card ι) : ∃ x : ι, x ∉ s := by
  by_contra! h
  have hle : Fintype.card ι ≤ s.card := by
    calc
      Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
      _ ≤ s.card := Finset.card_le_card fun x _ ↦ h x
  omega

private lemma eq_zero_of_add_mem_three {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {h : ℕ} {π : ι → Submodule F V} (hπ : IsPseudoArc h 3 π)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {va vb vc : V} (ha : va ∈ π a) (hb : vb ∈ π b) (hc : vc ∈ π c)
    (hsum : va + vb + vc = 0) : va = 0 ∧ vb = 0 ∧ vc = 0 := by
  classical
  obtain ⟨hV, hdim, _, hspan⟩ := isPseudoArc_iff.mp hπ
  let S : (π a × π b × π c) →ₗ[F] V :=
    { toFun := fun x ↦ x.1.val + x.2.1.val + x.2.2.val
      map_add' := fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add] }
  have hcard3 : ({a, b, c} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hsurj : Function.Surjective S := fun v ↦ by
    have hv : v ∈ ⨆ j ∈ ({a, b, c} : Finset ι), π j := by
      rw [hspan {a, b, c} hcard3]; trivial
    have hsup : (⨆ j ∈ ({a, b, c} : Finset ι), π j) = π a ⊔ (π b ⊔ π c) := by
      rw [Finset.iSup_insert, Finset.iSup_insert, Finset.iSup_singleton]
    rw [hsup] at hv
    obtain ⟨va', hva', vbc, hvbc, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨vb', hvb', vc', hvc', rfl⟩ := Submodule.mem_sup.mp hvbc
    exact ⟨⟨⟨va', hva'⟩, ⟨vb', hvb'⟩, ⟨vc', hvc'⟩⟩, by simp [S, add_assoc]⟩
  have hfin : Module.finrank F (π a × π b × π c) = Module.finrank F V := by
    rw [Module.finrank_prod, Module.finrank_prod, hdim a, hdim b, hdim c, hV]
    ring
  have hinj : Function.Injective S :=
    (injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  have heq : (⟨⟨va, ha⟩, ⟨vb, hb⟩, ⟨vc, hc⟩⟩ : π a × π b × π c) = 0 :=
    hinj (by simp [S, hsum])
  exact ⟨congrArg (fun x : π a × π b × π c ↦ (x.1 : V)) heq,
    congrArg (fun x : π a × π b × π c ↦ (x.2.1 : V)) heq,
    congrArg (fun x : π a × π b × π c ↦ (x.2.2 : V)) heq⟩

private lemma disjoint_of_isPseudoArc_three {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [Fintype ι] (hcard : 3 ≤ Fintype.card ι)
    {h : ℕ} {π : ι → Submodule F V} (hπ : IsPseudoArc h 3 π) {a b : ι} (hab : a ≠ b) :
    Disjoint (π a) (π b) := by
  classical
  have hlt : ({a, b} : Finset ι).card < Fintype.card ι :=
    Finset.card_le_two.trans_lt (by omega)
  obtain ⟨c, hc⟩ := exists_notMem_finset {a, b} hlt
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  rw [Submodule.disjoint_def]
  intro w hwa hwb
  exact (eq_zero_of_add_mem_three hπ hab (Ne.symm hc.1) (Ne.symm hc.2) hwa
    ((π b).neg_mem hwb) (π c).zero_mem (by simp)).1

private lemma linearIndependent_fin_two_of_ne_span {E : Type*} [Field E] {v₁ v₂ : Fin 2 → E}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : Submodule.span E {v₁} ≠ Submodule.span E {v₂}) :
    LinearIndependent E ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have hv1_eq : v₁ = (-(c 0)⁻¹ * c 1) • v₂ := by
      have h1 : c 0 • v₁ = (-c 1) • v₂ := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hsum
      calc
        v₁ = (c 0)⁻¹ • (c 0 • v₁) := (inv_smul_smul₀ h0 v₁).symm
        _ = (c 0)⁻¹ • ((-c 1) • v₂) := by rw [h1]
        _ = (-(c 0)⁻¹ * c 1) • v₂ := by rw [smul_smul]; ring_nf
    have hc1 : c 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero, zero_smul] at hv1_eq
      exact hv₁ hv1_eq
    have hspan_eq : Submodule.span E {v₁} = Submodule.span E {v₂} := by
      refine le_antisymm
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv1_eq ▸
          Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      have h2 : v₂ = (-(c 1)⁻¹ * c 0) • v₁ := by
        have h1 : c 1 • v₂ = (-c 0) • v₁ := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hsum
        calc
          v₂ = (c 1)⁻¹ • (c 1 • v₂) := (inv_smul_smul₀ hc1 v₂).symm
          _ = (c 1)⁻¹ • ((-c 0) • v₁) := by rw [h1]
          _ = (-(c 1)⁻¹ * c 0) • v₁ := by rw [smul_smul]; ring_nf
      exact h2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact hne hspan_eq
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_smul, zero_add] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hv₂
  intro i
  fin_cases i <;> assumption

private lemma linearIndependent_of_det_fin_three_ne_zero {E : Type*} [Field E]
    {u₀ u₁ u₂ : Fin 3 → E} (hdet : Matrix.det (Matrix.of ![u₀, u₁, u₂]) ≠ 0) :
    LinearIndependent E ![u₀, u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc0 : c 0 * u₀ 0 + c 1 * u₁ 0 + c 2 * u₂ 0 = 0 := by
    simpa [Fin.sum_univ_three] using congrFun hc 0
  have hc1 : c 0 * u₀ 1 + c 1 * u₁ 1 + c 2 * u₂ 1 = 0 := by
    simpa [Fin.sum_univ_three] using congrFun hc 1
  have hc2 : c 0 * u₀ 2 + c 1 * u₁ 2 + c 2 * u₂ 2 = 0 := by
    simpa [Fin.sum_univ_three] using congrFun hc 2
  have hdet_eq : Matrix.det (Matrix.of ![u₀, u₁, u₂]) =
      u₀ 0 * u₁ 1 * u₂ 2 - u₀ 0 * u₁ 2 * u₂ 1 - u₀ 1 * u₁ 0 * u₂ 2 +
        u₀ 1 * u₁ 2 * u₂ 0 + u₀ 2 * u₁ 0 * u₂ 1 - u₀ 2 * u₁ 1 * u₂ 0 := by
    rw [Matrix.det_fin_three]
    rfl
  have hm0 : Matrix.det (Matrix.of ![u₀, u₁, u₂]) * c 0 = 0 := by
    rw [hdet_eq]
    linear_combination (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) * hc0 -
      (u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0) * hc1 + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * hc2
  have hm1 : Matrix.det (Matrix.of ![u₀, u₁, u₂]) * c 1 = 0 := by
    rw [hdet_eq]
    linear_combination -(u₀ 1 * u₂ 2 - u₀ 2 * u₂ 1) * hc0 +
      (u₀ 0 * u₂ 2 - u₀ 2 * u₂ 0) * hc1 - (u₀ 0 * u₂ 1 - u₀ 1 * u₂ 0) * hc2
  have hm2 : Matrix.det (Matrix.of ![u₀, u₁, u₂]) * c 2 = 0 := by
    rw [hdet_eq]
    linear_combination (u₀ 1 * u₁ 2 - u₀ 2 * u₁ 1) * hc0 -
      (u₀ 0 * u₁ 2 - u₀ 2 * u₁ 0) * hc1 + (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0) * hc2
  have h0 : c 0 = 0 := (mul_eq_zero.mp hm0).resolve_left hdet
  have h1 : c 1 = 0 := (mul_eq_zero.mp hm1).resolve_left hdet
  have h2 : c 2 = 0 := (mul_eq_zero.mp hm2).resolve_left hdet
  intro i
  fin_cases i <;> assumption

private lemma linearIndependent_three_swap01 {E : Type*} [Field E] {u₀ u₁ u₂ : Fin 3 → E}
    (h : LinearIndependent E ![u₀, u₁, u₂]) : LinearIndependent E ![u₁, u₀, u₂] := by
  convert h.comp (Equiv.swap (0 : Fin 3) 1) (Equiv.injective _) using 1
  ext i
  fin_cases i <;> rfl

private lemma linearIndependent_three_swap12 {E : Type*} [Field E] {u₀ u₁ u₂ : Fin 3 → E}
    (h : LinearIndependent E ![u₀, u₁, u₂]) : LinearIndependent E ![u₀, u₂, u₁] := by
  convert h.comp (Equiv.swap (1 : Fin 3) 2) (Equiv.injective _) using 1
  ext i
  fin_cases i <;> rfl

private lemma span_restrict_map_eq_iff {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {k : ℕ} (e : (Fin k → E) ≃ₗ[F] V) {v : Fin k → E}
    (w : Fin k → E) :
    ((Submodule.span E {v}).restrictScalars F).map e.toLinearMap =
        ((Submodule.span E {w}).restrictScalars F).map e.toLinearMap ↔
      Submodule.span E {v} = Submodule.span E {w} := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (fun M : Submodule E (Fin k → E) ↦
    (M.restrictScalars F).map e.toLinearMap) h⟩
  have hsub := Submodule.map_injective_of_injective e.injective h
  ext x
  exact iff_of_eq (congrArg (fun M : Submodule F (Fin k → E) ↦ x ∈ M) hsub)

private lemma span_singleton_smul_eq {E M : Type*} [Field E] [AddCommGroup M] [Module E M]
    {a : E} (ha : a ≠ 0) (u : M) :
    Submodule.span E {a • u} = Submodule.span E {u} := by
  refine le_antisymm
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.smul_mem _ a (Submodule.subset_span rfl))))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  have hx : a⁻¹ • (a • u) ∈ Submodule.span E {a • u} :=
    Submodule.smul_mem _ a⁻¹ (Submodule.subset_span (Set.mem_singleton _))
  rwa [inv_smul_smul₀ ha] at hx

/-- **Coordinate normalization of a parameter-3 pseudo-arc**: for a finite pseudo-arc
`π : ι → Submodule F V` (`4 ≤ Fintype.card ι`) of `(h - 1)`-spaces of parameter `3`
(`h = Module.finrank F E`) whose projection from some `π i₀` lies in a Desarguesian spread over
`E`, there exist pairwise distinct indices `i₀, i₁, i₂, i₃ : ι`, an `F`-linear isomorphism
`Φ : (Fin 3 → E) ≃ₗ[F] V`, scalar slopes `c : ι → E`, and `f : ι → (E →ₗ[F] E)` putting
`π i₀, π i₁, π i₂` on the coordinate `E`-lines, `c i₃ = 1`, `f i₃ = 1`, `c` nonzero and
injective on `ι \ {i₀, i₁, i₂}`, and `Φ v ∈ π i ↔ v 1 = c i * v 0 ∧ v 2 = f i (v 0)`. -/
theorem exists_normalized_pseudoArc_coords
    {F E V ι : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [FiniteDimensional F E] [Fintype ι]
    (hcard : 4 ≤ Fintype.card ι) {π : ι → Submodule F V}
    (hπ : IsPseudoArc (Module.finrank F E) 3 π)
    (hproj : ∃ i : ι, ∃ S' : Set (Submodule F (V ⧸ π i)),
      IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProj π i) ⊆ S') :
    ∃ (i₀ i₁ i₂ i₃ : ι) (Φ : (Fin 3 → E) ≃ₗ[F] V) (c : ι → E) (f : ι → (E →ₗ[F] E)),
      i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      π i₀ = ((Submodule.span E {![0, 0, 1]}).restrictScalars F).map Φ.toLinearMap ∧
      π i₁ = ((Submodule.span E {![1, 0, 0]}).restrictScalars F).map Φ.toLinearMap ∧
      π i₂ = ((Submodule.span E {![0, 1, 0]}).restrictScalars F).map Φ.toLinearMap ∧
      c i₃ = 1 ∧ f i₃ = 1 ∧
      (∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → c i ≠ 0) ∧
      (∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j → c i ≠ c j) ∧
      (∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → ∀ v : Fin 3 → E,
        Φ v ∈ π i ↔ v 1 = c i * v 0 ∧ v 2 = f i (v 0)) := by
  classical
  obtain ⟨hV, hdim, _, _⟩ := isPseudoArc_iff.mp hπ
  have : FiniteDimensional F V :=
    Module.finite_of_finrank_pos (by rw [hV]; exact Nat.mul_pos (by decide) Module.finrank_pos)
  obtain ⟨i₀, S', hS', hproj_sub⟩ := hproj
  obtain ⟨e', he'⟩ := (isDesarguesianSpread_iff E).mp hS'
  have hproj_arc : IsPseudoArc (Module.finrank F E) 2 (projSystemProj π i₀) :=
    IsPseudoArc.proj hπ (by decide) (by omega) i₀
  have hproj_inj := (isPseudoArc_iff.mp hproj_arc).2.2.1
  obtain ⟨i₁, hi₁⟩ := exists_notMem_finset ({i₀} : Finset ι) (by simp; omega)
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ hi₁ (Finset.mem_singleton.mpr h.symm)
  obtain ⟨i₂, hi₂⟩ :=
    exists_notMem_finset ({i₀, i₁} : Finset ι) (Finset.card_le_two.trans_lt (by omega))
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₂
  have hi₀₂ : i₀ ≠ i₂ := Ne.symm hi₂.1
  have hi₁₂ : i₁ ≠ i₂ := Ne.symm hi₂.2
  have hcard3 : ({i₀, i₁, i₂} : Finset ι).card < Fintype.card ι :=
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)).trans_lt (by omega)
  obtain ⟨i₃, hi₃⟩ := exists_notMem_finset {i₀, i₁, i₂} hcard3
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at hi₃
  have hi₀₃ : i₀ ≠ i₃ := Ne.symm hi₃.1
  have hi₁₃ : i₁ ≠ i₃ := Ne.symm hi₃.2.1
  have hi₂₃ : i₂ ≠ i₃ := Ne.symm hi₃.2.2
  have hex_vec : ∀ j (hj : j ≠ i₀), ∃ v : Fin 2 → E, v ≠ 0 ∧
      projSystemProj π i₀ ⟨j, hj⟩ = ((Submodule.span E {v}).restrictScalars F).map e'.toLinearMap :=
    fun j hj ↦ by
      have hjS' : projSystemProj π i₀ ⟨j, hj⟩ ∈ S' := hproj_sub ⟨⟨j, hj⟩, rfl⟩
      rw [he'] at hjS'
      obtain ⟨U, hU, hUe⟩ := hjS'
      obtain ⟨v, hv, rfl⟩ := mem_stdDesarguesianSpread.mp hU
      exact ⟨v, hv, hUe.symm⟩
  obtain ⟨u₁, hu₁0, hu₁⟩ := hex_vec i₁ hi₀₁.symm
  obtain ⟨u₂, hu₂0, hu₂⟩ := hex_vec i₂ hi₀₂.symm
  obtain ⟨u₃, hu₃0, hu₃⟩ := hex_vec i₃ hi₀₃.symm
  have hne_span : ∀ {a b : ι} (ha : a ≠ i₀) (hb : b ≠ i₀) (hab : a ≠ b)
      {va vb : Fin 2 → E},
      projSystemProj π i₀ ⟨a, ha⟩ = ((Submodule.span E {va}).restrictScalars F).map e'.toLinearMap →
      projSystemProj π i₀ ⟨b, hb⟩ = ((Submodule.span E {vb}).restrictScalars F).map e'.toLinearMap →
      Submodule.span E {va} ≠ Submodule.span E {vb} := by
    intro a b ha hb hab va vb hva hvb hspan_eq
    apply hab
    have hpeq : projSystemProj π i₀ ⟨a, ha⟩ = projSystemProj π i₀ ⟨b, hb⟩ := by
      rw [hva, hvb, (span_restrict_map_eq_iff e' vb).mpr hspan_eq]
    exact congrArg Subtype.val (hproj_inj hpeq)
  have hli₁₂ : LinearIndependent E ![u₁, u₂] :=
    linearIndependent_fin_two_of_ne_span hu₁0 hu₂0
      (hne_span hi₀₁.symm hi₀₂.symm hi₁₂ hu₁ hu₂)
  let b₂ : Module.Basis (Fin 2) E (Fin 2 → E) :=
    basisOfLinearIndependentOfCardEqFinrank hli₁₂ (by simp)
  have hb₂0 : b₂ 0 = u₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli₁₂ _) 0
  have hb₂1 : b₂ 1 = u₂ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli₁₂ _) 1
  set α : E := b₂.repr u₃ 0
  set β : E := b₂.repr u₃ 1
  have hu₃_eq : u₃ = α • u₁ + β • u₂ := by
    have h := (b₂.sum_repr u₃).symm
    rw [Fin.sum_univ_two, hb₂0, hb₂1] at h
    exact h
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hu₃_eq
    have hβ : β ≠ 0 := fun hb0 ↦ hu₃0 (by rw [hu₃_eq, hb0, zero_smul])
    exact hne_span hi₀₃.symm hi₀₂.symm hi₂₃.symm hu₃ hu₂
      (hu₃_eq ▸ span_singleton_smul_eq hβ u₂)
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hu₃_eq
    exact hne_span hi₀₃.symm hi₀₁.symm hi₁₃.symm hu₃ hu₁
      (hu₃_eq ▸ span_singleton_smul_eq hα u₁)
  let T_lin : (Fin 2 → E) →ₗ[E] (Fin 2 → E) :=
    { toFun := fun x ↦ (α * x 0) • u₁ + (β * x 1) • u₂
      map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
        ring_nf }
  have hT_inj : Function.Injective T_lin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hlin := (Fintype.linearIndependent_iff.mp hli₁₂) ![α * x 0, β * x 1] (by
      simpa [Fin.sum_univ_two, T_lin] using hx)
    have hx0 : x 0 = 0 := (mul_eq_zero.mp (hlin 0)).resolve_left hα
    have hx1 : x 1 = 0 := (mul_eq_zero.mp (hlin 1)).resolve_left hβ
    ext k; fin_cases k <;> assumption
  let T : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) :=
    LinearEquiv.ofBijective T_lin
      ⟨hT_inj, (injective_iff_surjective_of_finrank_eq_finrank rfl).mp hT_inj⟩
  let ψ : (Fin 2 → E) ≃ₗ[F] (V ⧸ π i₀) := (T.restrictScalars F).trans e'
  have hmap_T : ∀ v : Fin 2 → E,
      ((Submodule.span E {v}).restrictScalars F).map ψ.toLinearMap =
        ((Submodule.span E {T v}).restrictScalars F).map e'.toLinearMap := fun v ↦ by
    ext q
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton,
      ψ, LinearEquiv.coe_trans, LinearEquiv.coe_toLinearMap, comp_apply,
      LinearEquiv.restrictScalars_apply]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨T (a • v), ⟨a, (T.map_smul a v).symm⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a • v, ⟨a, rfl⟩, by rw [T.map_smul]⟩
  have hproj_i₁ : projSystemProj π i₀ ⟨i₁, hi₀₁.symm⟩ =
      ((Submodule.span E {![1, 0]}).restrictScalars F).map ψ.toLinearMap := by
    rw [hmap_T, hu₁, span_restrict_map_eq_iff]
    have hT10 : T ![1, 0] = α • u₁ := by change T_lin ![1, 0] = α • u₁; simp [T_lin]
    exact hT10 ▸ (span_singleton_smul_eq hα u₁).symm
  have hproj_i₂ : projSystemProj π i₀ ⟨i₂, hi₀₂.symm⟩ =
      ((Submodule.span E {![0, 1]}).restrictScalars F).map ψ.toLinearMap := by
    rw [hmap_T, hu₂, span_restrict_map_eq_iff]
    have hT01 : T ![0, 1] = β • u₂ := by change T_lin ![0, 1] = β • u₂; simp [T_lin]
    exact hT01 ▸ (span_singleton_smul_eq hβ u₂).symm
  have hproj_i₃ : projSystemProj π i₀ ⟨i₃, hi₀₃.symm⟩ =
      ((Submodule.span E {![1, 1]}).restrictScalars F).map ψ.toLinearMap := by
    rw [hmap_T, hu₃, span_restrict_map_eq_iff]
    have hT11 : T ![1, 1] = u₃ := by change T_lin ![1, 1] = u₃; simp [T_lin, hu₃_eq]
    rw [hT11]
  have hproj_other : ∀ j (hj : j ≠ i₀), j ≠ i₁ → j ≠ i₂ → ∃ c_j : E, c_j ≠ 0 ∧
      projSystemProj π i₀ ⟨j, hj⟩ =
        ((Submodule.span E {![1, c_j]}).restrictScalars F).map ψ.toLinearMap := by
    intro j hj hj₁ hj₂
    obtain ⟨vj, hvj0, hvj⟩ := hex_vec j hj
    let w : Fin 2 → E := T.symm vj
    have hw0 : w ≠ 0 := fun hw ↦ hvj0 (by simpa [w] using congrArg T hw)
    have hTw : T w = vj := T.apply_symm_apply vj
    have hw_proj : projSystemProj π i₀ ⟨j, hj⟩ =
        ((Submodule.span E {w}).restrictScalars F).map ψ.toLinearMap := by
      rw [hmap_T, hTw, hvj]
    have hw0_ne : w 0 ≠ 0 := by
      intro h0
      have hw1 : w 1 ≠ 0 := fun h1 ↦ hw0 (by ext k; fin_cases k <;> assumption)
      have heq_p : projSystemProj π i₀ ⟨j, hj⟩ = projSystemProj π i₀ ⟨i₂, hi₀₂.symm⟩ := by
        rw [hw_proj, hproj_i₂, span_restrict_map_eq_iff]
        have hw_eq : w = w 1 • ![0, 1] := by ext k; fin_cases k <;> simp [h0]
        exact hw_eq ▸ span_singleton_smul_eq hw1 ![0, 1]
      exact hj₂ (congrArg Subtype.val (hproj_inj heq_p))
    have hw1_ne : w 1 ≠ 0 := by
      intro h1
      have heq_p : projSystemProj π i₀ ⟨j, hj⟩ = projSystemProj π i₀ ⟨i₁, hi₀₁.symm⟩ := by
        rw [hw_proj, hproj_i₁, span_restrict_map_eq_iff]
        have hw_eq : w = w 0 • ![1, 0] := by ext k; fin_cases k <;> simp [h1]
        exact hw_eq ▸ span_singleton_smul_eq hw0_ne ![1, 0]
      exact hj₁ (congrArg Subtype.val (hproj_inj heq_p))
    refine ⟨(w 0)⁻¹ * w 1, mul_ne_zero (inv_ne_zero hw0_ne) hw1_ne, ?_⟩
    rw [hw_proj, span_restrict_map_eq_iff]
    have hw_eq : w = w 0 • ![1, (w 0)⁻¹ * w 1] := by
      ext k; fin_cases k <;> simp [← mul_assoc, mul_inv_cancel₀ hw0_ne]
    have hs := span_singleton_smul_eq hw0_ne ![1, (w 0)⁻¹ * w 1]
    rwa [← hw_eq] at hs
  let c : ι → E := fun j ↦
    if h : j ≠ i₀ ∧ j ≠ i₁ ∧ j ≠ i₂ then (hproj_other j h.1 h.2.1 h.2.2).choose else 0
  have hc_ne : ∀ j, j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → c j ≠ 0 := fun j hj₀ hj₁ hj₂ ↦ by
    dsimp only [c]
    split_ifs with h
    · exact (hproj_other j h.1 h.2.1 h.2.2).choose_spec.1
    · exact absurd ⟨hj₀, hj₁, hj₂⟩ h
  have hproj_c : ∀ j (hj₀ : j ≠ i₀), j ≠ i₁ → j ≠ i₂ →
      projSystemProj π i₀ ⟨j, hj₀⟩ =
        ((Submodule.span E {![1, c j]}).restrictScalars F).map ψ.toLinearMap :=
    fun j hj₀ hj₁ hj₂ ↦ by
      dsimp only [c]
      split_ifs with h
      · exact (hproj_other j h.1 h.2.1 h.2.2).choose_spec.2
      · exact absurd ⟨hj₀, hj₁, hj₂⟩ h
  have hc_i₃ : c i₃ = 1 := by
    have hsp : ((Submodule.span E {![1, c i₃]}).restrictScalars F).map ψ.toLinearMap =
        ((Submodule.span E {![1, 1]}).restrictScalars F).map ψ.toLinearMap := by
      rw [← hproj_c i₃ hi₀₃.symm hi₁₃.symm hi₂₃.symm, hproj_i₃]
    rw [span_restrict_map_eq_iff] at hsp
    have hmem : (![1, c i₃] : Fin 2 → E) ∈ Submodule.span E {![1, 1]} :=
      hsp ▸ Submodule.subset_span rfl
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have ha0 : a = 1 := by simpa using congrFun ha 0
    have ha1 := congrFun ha 1
    simpa [ha0] using ha1.symm
  have hc_inj : ∀ j l, j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → l ≠ i₀ → l ≠ i₁ → l ≠ i₂ → j ≠ l →
      c j ≠ c l := by
    intro j l hj₀ hj₁ hj₂ hl₀ hl₁ hl₂ hjl heq
    apply hjl
    have hpeq : projSystemProj π i₀ ⟨j, hj₀⟩ = projSystemProj π i₀ ⟨l, hl₀⟩ := by
      rw [hproj_c j hj₀ hj₁ hj₂, hproj_c l hl₀ hl₁ hl₂, heq]
    exact congrArg Subtype.val (hproj_inj hpeq)
  let qEquiv : ∀ (j : ι) (hj₀ : j ≠ i₀), π j ≃ₗ[F] projSystemProj π i₀ ⟨j, hj₀⟩ :=
    fun j hj₀ ↦
      let qlin : π j →ₗ[F] projSystemProj π i₀ ⟨j, hj₀⟩ :=
        { toFun := fun x ↦ ⟨(π i₀).mkQ x.val, Submodule.mem_map_of_mem x.property⟩
          map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun r x ↦ Subtype.ext (map_smul _ _ _) }
      have hqlin_inj : Function.Injective qlin := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have hx0 : (π i₀).mkQ x.val = 0 := congrArg Subtype.val hx
        have hx_i₀ : x.val ∈ π i₀ := (Submodule.Quotient.mk_eq_zero (π i₀)).mp hx0
        have hdisj := disjoint_of_isPseudoArc_three (by omega) hπ hj₀.symm
        exact Subtype.ext (Submodule.disjoint_def.mp hdisj x.val hx_i₀ x.property)
      have hdim_eq : Module.finrank F (π j) = Module.finrank F (projSystemProj π i₀ ⟨j, hj₀⟩) :=
        (hdim j).trans ((isPseudoArc_iff.mp hproj_arc).2.1 ⟨j, hj₀⟩).symm
      LinearEquiv.ofBijective qlin
        ⟨hqlin_inj, (injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hqlin_inj⟩
  have hmem_i₁ : ∀ x : E, ψ ![x, 0] ∈ projSystemProj π i₀ ⟨i₁, hi₀₁.symm⟩ := fun x ↦ by
    rw [hproj_i₁, Submodule.mem_map]
    exact ⟨![x, 0], Submodule.mem_span_singleton.mpr ⟨x, by ext k; fin_cases k <;> simp⟩, rfl⟩
  have hmem_i₂ : ∀ y : E, ψ ![0, y] ∈ projSystemProj π i₀ ⟨i₂, hi₀₂.symm⟩ := fun y ↦ by
    rw [hproj_i₂, Submodule.mem_map]
    exact ⟨![0, y], Submodule.mem_span_singleton.mpr ⟨y, by ext k; fin_cases k <;> simp⟩, rfl⟩
  have hmem_i₃ : ∀ x : E, ψ ![x, x] ∈ projSystemProj π i₀ ⟨i₃, hi₀₃.symm⟩ := fun x ↦ by
    rw [hproj_i₃, Submodule.mem_map]
    exact ⟨![x, x], Submodule.mem_span_singleton.mpr ⟨x, by ext k; fin_cases k <;> simp⟩, rfl⟩
  let ι₁ : E →ₗ[F] V :=
    { toFun := fun x ↦ ((qEquiv i₁ hi₀₁.symm).symm ⟨ψ ![x, 0], hmem_i₁ x⟩).val
      map_add' := fun x y ↦ by
        have hadd : (⟨ψ ![x + y, 0], hmem_i₁ (x + y)⟩ : projSystemProj π i₀ ⟨i₁, hi₀₁.symm⟩) =
            ⟨ψ ![x, 0], hmem_i₁ x⟩ + ⟨ψ ![y, 0], hmem_i₁ y⟩ := by
          ext; change ψ ![x + y, 0] = ψ ![x, 0] + ψ ![y, 0]
          rw [← map_add]; congr 1; ext k; fin_cases k <;> simp
        rw [hadd, map_add, Submodule.coe_add]
      map_smul' := fun r x ↦ by
        have hsm : (⟨ψ ![r • x, 0], hmem_i₁ (r • x)⟩ : projSystemProj π i₀ ⟨i₁, hi₀₁.symm⟩) =
            r • ⟨ψ ![x, 0], hmem_i₁ x⟩ := by
          ext; change ψ ![r • x, 0] = r • ψ ![x, 0]
          rw [← map_smul]; congr 1; ext k; fin_cases k <;> simp
        rw [hsm, map_smul]; rfl }
  let ι₂ : E →ₗ[F] V :=
    { toFun := fun y ↦ ((qEquiv i₂ hi₀₂.symm).symm ⟨ψ ![0, y], hmem_i₂ y⟩).val
      map_add' := fun x y ↦ by
        have hadd : (⟨ψ ![0, x + y], hmem_i₂ (x + y)⟩ : projSystemProj π i₀ ⟨i₂, hi₀₂.symm⟩) =
            ⟨ψ ![0, x], hmem_i₂ x⟩ + ⟨ψ ![0, y], hmem_i₂ y⟩ := by
          ext; change ψ ![0, x + y] = ψ ![0, x] + ψ ![0, y]
          rw [← map_add]; congr 1; ext k; fin_cases k <;> simp
        rw [hadd, map_add, Submodule.coe_add]
      map_smul' := fun r y ↦ by
        have hsm : (⟨ψ ![0, r • y], hmem_i₂ (r • y)⟩ : projSystemProj π i₀ ⟨i₂, hi₀₂.symm⟩) =
            r • ⟨ψ ![0, y], hmem_i₂ y⟩ := by
          ext; change ψ ![0, r • y] = r • ψ ![0, y]
          rw [← map_smul]; congr 1; ext k; fin_cases k <;> simp
        rw [hsm, map_smul]; rfl }
  let ι₃ : E →ₗ[F] V :=
    { toFun := fun x ↦ ((qEquiv i₃ hi₀₃.symm).symm ⟨ψ ![x, x], hmem_i₃ x⟩).val
      map_add' := fun x y ↦ by
        have hadd : (⟨ψ ![x + y, x + y], hmem_i₃ (x + y)⟩ : projSystemProj π i₀ ⟨i₃, hi₀₃.symm⟩) =
            ⟨ψ ![x, x], hmem_i₃ x⟩ + ⟨ψ ![y, y], hmem_i₃ y⟩ := by
          ext; change ψ ![x + y, x + y] = ψ ![x, x] + ψ ![y, y]
          rw [← map_add]; congr 1; ext k; fin_cases k <;> simp
        rw [hadd, map_add, Submodule.coe_add]
      map_smul' := fun r x ↦ by
        have hsm : (⟨ψ ![r • x, r • x], hmem_i₃ (r • x)⟩ : projSystemProj π i₀ ⟨i₃, hi₀₃.symm⟩) =
            r • ⟨ψ ![x, x], hmem_i₃ x⟩ := by
          ext; change ψ ![r • x, r • x] = r • ψ ![x, x]
          rw [← map_smul]; congr 1; ext k; fin_cases k <;> simp
        rw [hsm, map_smul]; rfl }
  let ι₀ : E →ₗ[F] V := ι₃ - ι₁ - ι₂
  have hq₁ : ∀ x : E, (π i₀).mkQ (ι₁ x) = ψ ![x, 0] := fun x ↦
    congrArg Subtype.val ((qEquiv i₁ hi₀₁.symm).apply_symm_apply ⟨ψ ![x, 0], hmem_i₁ x⟩)
  have hq₂ : ∀ y : E, (π i₀).mkQ (ι₂ y) = ψ ![0, y] := fun y ↦
    congrArg Subtype.val ((qEquiv i₂ hi₀₂.symm).apply_symm_apply ⟨ψ ![0, y], hmem_i₂ y⟩)
  have hq₃ : ∀ x : E, (π i₀).mkQ (ι₃ x) = ψ ![x, x] := fun x ↦
    congrArg Subtype.val ((qEquiv i₃ hi₀₃.symm).apply_symm_apply ⟨ψ ![x, x], hmem_i₃ x⟩)
  have hι₀_mem : ∀ z : E, ι₀ z ∈ π i₀ := fun z ↦ by
    rw [← Submodule.Quotient.mk_eq_zero (π i₀)]
    change (π i₀).mkQ (ι₃ z - ι₁ z - ι₂ z) = 0
    rw [map_sub, map_sub, hq₃, hq₁, hq₂, sub_sub, ← map_add,
      show (![z, 0] : Fin 2 → E) + ![0, z] = ![z, z] by ext k; fin_cases k <;> simp, sub_self]
  have hι₀_inj : Function.Injective ι₀ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hsum : ι₁ z + ι₂ z + (-ι₃ z) = 0 := by
      have hz' : ι₃ z - ι₁ z - ι₂ z = 0 := hz
      rw [show ι₁ z + ι₂ z + -ι₃ z = -(ι₃ z - ι₁ z - ι₂ z) by abel, hz', neg_zero]
    have hzero := (eq_zero_of_add_mem_three hπ hi₁₂ hi₁₃ hi₂₃
      (((qEquiv i₁ hi₀₁.symm).symm _).property)
      (((qEquiv i₂ hi₀₂.symm).symm _).property)
      ((π i₃).neg_mem (((qEquiv i₃ hi₀₃.symm).symm _).property)) hsum).2.2
    have hι₃0 : ι₃ z = 0 := neg_eq_zero.mp hzero
    have hψ0 : ψ ![z, z] = 0 := by rw [← hq₃ z, hι₃0, map_zero]
    have hzz : (![z, z] : Fin 2 → E) = 0 := (map_eq_zero_iff ψ ψ.injective).mp hψ0
    exact congrFun hzz 0
  have hι₁_inj : Function.Injective ι₁ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hψ0 : ψ ![x, 0] = 0 := by rw [← hq₁ x, hx, map_zero]
    exact congrFun ((map_eq_zero_iff ψ ψ.injective).mp hψ0) 0
  have hι₂_inj : Function.Injective ι₂ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hψ0 : ψ ![0, y] = 0 := by rw [← hq₂ y, hy, map_zero]
    exact congrFun ((map_eq_zero_iff ψ ψ.injective).mp hψ0) 1
  let Φ_lin : (Fin 3 → E) →ₗ[F] V :=
    { toFun := fun v ↦ ι₁ (v 0) + ι₂ (v 1) + ι₀ (v 2)
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, map_add]
        abel
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul, smul_add] }
  have hΦ_mkQ : ∀ v : Fin 3 → E, (π i₀).mkQ (Φ_lin v) = ψ ![v 0, v 1] := fun v ↦ by
    have h0 : (π i₀).mkQ (ι₀ (v 2)) = 0 := (Submodule.Quotient.mk_eq_zero (π i₀)).mpr (hι₀_mem _)
    simp only [Φ_lin, coe_mk, AddHom.coe_mk, map_add, hq₁, hq₂, h0, add_zero]
    rw [← map_add]
    congr 1
    ext k; fin_cases k <;> simp
  have hΦ_inj : Function.Injective Φ_lin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hψ0 : ψ ![v 0, v 1] = 0 := by rw [← hΦ_mkQ v, hv, map_zero]
    have hv01 : (![v 0, v 1] : Fin 2 → E) = 0 := (map_eq_zero_iff ψ ψ.injective).mp hψ0
    have hv0 : v 0 = 0 := congrFun hv01 0
    have hv1 : v 1 = 0 := congrFun hv01 1
    have hv2 : v 2 = 0 := hι₀_inj <| by
      simpa [Φ_lin, hv0, hv1] using hv
    ext k; fin_cases k <;> assumption
  have hfin_eq : Module.finrank F (Fin 3 → E) = Module.finrank F V := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hV]
  let Φ : (Fin 3 → E) ≃ₗ[F] V :=
    LinearEquiv.ofBijective Φ_lin
      ⟨hΦ_inj, (injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΦ_inj⟩
  have hΦ_app : ∀ v : Fin 3 → E, Φ v = ι₁ (v 0) + ι₂ (v 1) + ι₀ (v 2) := fun _ ↦ rfl
  have hΦ_mkQ' : ∀ v : Fin 3 → E, (π i₀).mkQ (Φ v) = ψ ![v 0, v 1] := hΦ_mkQ
  have hrange_eq : ∀ (ιk : E →ₗ[F] V) (k : ι),
      Function.Injective ιk → (∀ x : E, ιk x ∈ π k) → range ιk = π k := by
    intro ιk k hkinj hkmem
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩; exact hkmem x
    · rw [finrank_range_of_inj hkinj, hdim k]
  have hπ₀_eq : π i₀ = ((Submodule.span E {![0, 0, 1]}).restrictScalars F).map Φ.toLinearMap := by
    rw [← hrange_eq ι₀ i₀ hι₀_inj hι₀_mem]
    ext w; simp only [mem_range, Submodule.mem_map, Submodule.restrictScalars_mem,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨![0, 0, z], ⟨z, by ext k; fin_cases k <;> simp⟩, ?_⟩
      simp [hΦ_app]
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, by simp [hΦ_app]⟩
  have hπ₁_eq : π i₁ = ((Submodule.span E {![1, 0, 0]}).restrictScalars F).map Φ.toLinearMap := by
    rw [← hrange_eq ι₁ i₁ hι₁_inj fun x ↦ ((qEquiv i₁ hi₀₁.symm).symm _).property]
    ext w; simp only [mem_range, Submodule.mem_map, Submodule.restrictScalars_mem,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨![x, 0, 0], ⟨x, by ext k; fin_cases k <;> simp⟩, ?_⟩
      simp [hΦ_app]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, by simp [hΦ_app]⟩
  have hπ₂_eq : π i₂ = ((Submodule.span E {![0, 1, 0]}).restrictScalars F).map Φ.toLinearMap := by
    rw [← hrange_eq ι₂ i₂ hι₂_inj fun y ↦ ((qEquiv i₂ hi₀₂.symm).symm _).property]
    ext w; simp only [mem_range, Submodule.mem_map, Submodule.restrictScalars_mem,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨![0, y, 0], ⟨y, by ext k; fin_cases k <;> simp⟩, ?_⟩
      simp [hΦ_app]
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, by simp [hΦ_app]⟩
  have hmem_c : ∀ (j : ι) (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) (hj₂ : j ≠ i₂) (x : E),
      ψ ![x, c j * x] ∈ projSystemProj π i₀ ⟨j, hj₀⟩ := fun j hj₀ hj₁ hj₂ x ↦ by
    rw [hproj_c j hj₀ hj₁ hj₂, Submodule.mem_map]
    exact ⟨![x, c j * x],
      Submodule.mem_span_singleton.mpr ⟨x, by ext k; fin_cases k <;> simp [mul_comm]⟩, rfl⟩
  let u : ∀ j : ι, E →ₗ[F] (Fin 3 → E) := fun j ↦
    if h : j ≠ i₀ ∧ j ≠ i₁ ∧ j ≠ i₂ then
      { toFun := fun x ↦ Φ.symm ((qEquiv j h.1).symm ⟨ψ ![x, c j * x],
        hmem_c j h.1 h.2.1 h.2.2 x⟩).val
        map_add' := fun x y ↦ by
          have hadd : (⟨ψ ![x + y, c j * (x + y)], hmem_c j h.1 h.2.1 h.2.2 (x + y)⟩ :
              projSystemProj π i₀ ⟨j, h.1⟩) =
              ⟨ψ ![x, c j * x], hmem_c j h.1 h.2.1 h.2.2 x⟩ +
              ⟨ψ ![y, c j * y], hmem_c j h.1 h.2.1 h.2.2 y⟩ := by
            ext; change ψ ![x + y, c j * (x + y)] = ψ ![x, c j * x] + ψ ![y, c j * y]
            rw [← map_add]; congr 1; ext k; fin_cases k <;> simp [mul_add]
          rw [hadd, map_add, Submodule.coe_add, map_add]
        map_smul' := fun r x ↦ by
          have hsm : (⟨ψ ![r • x, c j * (r • x)], hmem_c j h.1 h.2.1 h.2.2 (r • x)⟩ :
              projSystemProj π i₀ ⟨j, h.1⟩) =
              r • ⟨ψ ![x, c j * x], hmem_c j h.1 h.2.1 h.2.2 x⟩ := by
            ext; change ψ ![r • x, c j * (r • x)] = r • ψ ![x, c j * x]
            rw [← map_smul]; congr 1; ext k; fin_cases k <;> simp [Algebra.smul_def]
            ring
          simp only [hsm, map_smul, SetLike.val_smul, RingHom.id_apply] }
    else 0
  let f : ι → (E →ₗ[F] E) := fun j ↦ (proj (2 : Fin 3)).comp (u j)
  have hu_coords : ∀ j (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) (hj₂ : j ≠ i₂) (x : E),
      (u j x) 0 = x ∧ (u j x) 1 = c j * x ∧ Φ (u j x) ∈ π j := fun j hj₀ hj₁ hj₂ x ↦ by
    have hq_eq : (π i₀).mkQ (Φ (u j x)) = ψ ![x, c j * x] := by
      dsimp only [u]
      split_ifs with h
      · simp only [coe_mk, AddHom.coe_mk, Φ.apply_symm_apply]
        exact congrArg Subtype.val ((qEquiv j h.1).apply_symm_apply _)
      · exact absurd ⟨hj₀, hj₁, hj₂⟩ h
    have hmem_π : Φ (u j x) ∈ π j := by
      dsimp only [u]
      split_ifs with h
      · simp only [coe_mk, AddHom.coe_mk, Φ.apply_symm_apply]
        exact ((qEquiv j h.1).symm _).property
      · exact absurd ⟨hj₀, hj₁, hj₂⟩ h
    have hmk : (π i₀).mkQ (Φ (u j x)) = ψ ![(u j x) 0, (u j x) 1] := hΦ_mkQ' (u j x)
    have hψ_eq := ψ.injective (hmk.symm.trans hq_eq)
    exact ⟨congrFun hψ_eq 0, congrFun hψ_eq 1, hmem_π⟩
  have hmem_iff : ∀ j (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) (hj₂ : j ≠ i₂) (v : Fin 3 → E),
      Φ v ∈ π j ↔ v 1 = c j * v 0 ∧ v 2 = f j (v 0) := by
    intro j hj₀ hj₁ hj₂ v
    constructor
    · intro hv
      have hqv : (π i₀).mkQ (Φ v) ∈ projSystemProj π i₀ ⟨j, hj₀⟩ := Submodule.mem_map_of_mem hv
      rw [hΦ_mkQ' v, hproj_c j hj₀ hj₁ hj₂, Submodule.mem_map] at hqv
      obtain ⟨w, hw, ha⟩ := hqv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have ha_eq := ψ.injective ha
      have hv0 : v 0 = a := by simpa using congrFun ha_eq.symm 0
      have hv1 : v 1 = c j * v 0 := by simpa [hv0, mul_comm] using congrFun ha_eq.symm 1
      have hsame : (⟨Φ v, hv⟩ : π j) =
          ⟨Φ (u j (v 0)), (hu_coords j hj₀ hj₁ hj₂ (v 0)).2.2⟩ := by
        apply (qEquiv j hj₀).injective
        ext
        change (π i₀).mkQ (Φ v) = (π i₀).mkQ (Φ (u j (v 0)))
        rw [hΦ_mkQ' v, hΦ_mkQ' (u j (v 0)), (hu_coords j hj₀ hj₁ hj₂ (v 0)).1,
          (hu_coords j hj₀ hj₁ hj₂ (v 0)).2.1, hv1]
      have hval : Φ v = Φ (u j (v 0)) := congrArg (fun x : π j ↦ (x : V)) hsame
      have hv_eq : v = u j (v 0) := Φ.injective hval
      exact ⟨hv1, congrFun hv_eq 2⟩
    · rintro ⟨hv1, hv2⟩
      have hv_eq : v = u j (v 0) := by
        ext k; fin_cases k
        · exact (hu_coords j hj₀ hj₁ hj₂ (v 0)).1.symm
        · dsimp; rw [hv1, (hu_coords j hj₀ hj₁ hj₂ (v 0)).2.1]
        · exact hv2
      rw [hv_eq]
      exact (hu_coords j hj₀ hj₁ hj₂ (v 0)).2.2
  have hf_i₃ : f i₃ = 1 := by
    ext x
    have hΦx : Φ ![x, x, x] = ι₃ x := by
      simp [hΦ_app, ι₀]
    have hmem3 : Φ ![x, x, x] ∈ π i₃ := by
      rw [hΦx]
      exact ((qEquiv i₃ hi₀₃.symm).symm _).property
    have hiff := (hmem_iff i₃ hi₀₃.symm hi₁₃.symm hi₂₃.symm ![x, x, x]).mp hmem3
    simpa using hiff.2.symm
  exact ⟨i₀, i₁, i₂, i₃, Φ, c, f, hi₀₁, hi₀₂, hi₀₃, hi₁₂, hi₁₃, hi₂₃,
    hπ₀_eq, hπ₁_eq, hπ₂_eq, hc_i₃, hf_i₃, hc_ne, hc_inj, hmem_iff⟩

/-- **Trace-adjoint injectivity properties**: in the normalized coordinate representation of a
parameter-`3` pseudo-arc over a finite field extension `E / F`, `g i := (f i).traceAdjoint`
satisfies `g i₃ = 1`, injectivity of `f i` and `g i` on `ι \ {i₀, i₁, i₂}`, injectivity of
`f i - f j`, `t ↦ g i t - g j t`, and `t ↦ c j * g i t - c i * g j t` for distinct `i, j`, and
injectivity of `t ↦ (c j - c l) * g i t + (c l - c i) * g j t + (c i - c j) * g l t` for
pairwise distinct `i, j, l`. -/
theorem traceAdjoint_injectivity_props
    {F E V ι : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    [AddCommGroup V] [Module F V] {π : ι → Submodule F V}
    (hπ : IsPseudoArc (Module.finrank F E) 3 π)
    {i₀ i₁ i₂ i₃ : ι} (hi₁₂ : i₁ ≠ i₂)
    (Φ : (Fin 3 → E) ≃ₗ[F] V) (c : ι → E) (f : ι → (E →ₗ[F] E))
    (hπ₁ : π i₁ = ((Submodule.span E {![1, 0, 0]}).restrictScalars F).map Φ.toLinearMap)
    (hπ₂ : π i₂ = ((Submodule.span E {![0, 1, 0]}).restrictScalars F).map Φ.toLinearMap)
    (hfi₃ : f i₃ = 1)
    (hc_ne : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → c i ≠ 0)
    (hc_inj : ∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j → c i ≠ c j)
    (hmem : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → ∀ v : Fin 3 → E,
      Φ v ∈ π i ↔ v 1 = c i * v 0 ∧ v 2 = f i (v 0)) :
    let g : ι → (E →ₗ[F] E) := fun i ↦ (f i).traceAdjoint
    g i₃ = 1 ∧
    (∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → Function.Injective (f i)) ∧
    (∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → Function.Injective (g i)) ∧
    (∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j →
      Function.Injective (f i - f j)) ∧
    (∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j →
      Function.Injective (fun t ↦ g i t - g j t)) ∧
    (∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j →
      Function.Injective (fun t ↦ c j * g i t - c i * g j t)) ∧
    (∀ i j l, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ →
      l ≠ i₀ → l ≠ i₁ → l ≠ i₂ → i ≠ j → i ≠ l → j ≠ l →
      Function.Injective (fun t ↦ (c j - c l) * g i t + (c l - c i) * g j t +
        (c i - c j) * g l t)) := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : FiniteDimensional F V := Module.finite_of_finrank_pos
    (by rw [(isPseudoArc_iff.mp hπ).1]; exact Nat.mul_pos (by decide) Module.finrank_pos)
  intro g
  have hΦ_i₁ : ∀ a : E, Φ ![a, 0, 0] ∈ π i₁ := fun a ↦ by
    rw [hπ₁, Submodule.mem_map]
    exact ⟨![a, 0, 0], Submodule.mem_span_singleton.mpr ⟨a, by ext k; fin_cases k <;> simp⟩, rfl⟩
  have hΦ_i₂ : ∀ b : E, Φ ![0, b, 0] ∈ π i₂ := fun b ↦ by
    rw [hπ₂, Submodule.mem_map]
    exact ⟨![0, b, 0], Submodule.mem_span_singleton.mpr ⟨b, by ext k; fin_cases k <;> simp⟩, rfl⟩
  have hf_inj : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → Function.Injective (f i) := by
    intro i hi₀ hi₁ hi₂
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum : Φ ![-x, 0, 0] + Φ ![0, -(c i * x), 0] + Φ ![x, c i * x, f i x] = 0 := by
      rw [← map_add, ← map_add]
      convert map_zero Φ using 2
      ext k; fin_cases k <;> simp [hx]
    have hzero := (eq_zero_of_add_mem_three hπ hi₁₂ hi₁.symm hi₂.symm (hΦ_i₁ (-x))
      (hΦ_i₂ (-(c i * x))) ((hmem i hi₀ hi₁ hi₂ _).mpr ⟨rfl, rfl⟩) hsum).2.2
    exact congrFun (Φ.injective (hzero.trans (map_zero Φ).symm)) 0
  have hf_mul_inj : ∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j →
      Function.Injective (fun t ↦ f i (c j * t) - f j (c i * t)) := by
    intro i j hi₀ hi₁ hi₂ hj₀ hj₁ hj₂ hij
    let T : E →ₗ[F] E :=
      (f i).comp (Algebra.lmul F E (c j)) - (f j).comp (Algebra.lmul F E (c i))
    change Function.Injective T
    rw [injective_iff_map_eq_zero]
    intro t ht
    have hrel : f i (c j * t) = f j (c i * t) := sub_eq_zero.mp ht
    have hsum : Φ ![-(c j - c i) * t, 0, 0] +
        Φ ![c j * t, c i * (c j * t), f i (c j * t)] +
        Φ ![-(c i * t), c j * (-(c i * t)), f j (-(c i * t))] = 0 := by
      rw [← map_add, ← map_add]
      convert map_zero Φ using 2
      ext k; fin_cases k <;> simp [map_neg, hrel] <;> ring
    have hzero := (eq_zero_of_add_mem_three hπ hi₁.symm hj₁.symm hij (hΦ_i₁ _)
      ((hmem i hi₀ hi₁ hi₂ _).mpr ⟨rfl, rfl⟩)
      ((hmem j hj₀ hj₁ hj₂ _).mpr ⟨rfl, rfl⟩) hsum).2.1
    have hcjt : c j * t = 0 := congrFun (Φ.injective (hzero.trans (map_zero Φ).symm)) 0
    exact (mul_eq_zero.mp hcjt).resolve_left (hc_ne j hj₀ hj₁ hj₂)
  have hf_sub_inj : ∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j →
      Function.Injective (f i - f j) := by
    intro i j hi₀ hi₁ hi₂ hj₀ hj₁ hj₂ hij
    rw [injective_iff_map_eq_zero]
    intro t ht
    have hrel : f i t = f j t := sub_eq_zero.mp ht
    have hsum : Φ ![0, -(c i - c j) * t, 0] +
        Φ ![t, c i * t, f i t] +
        Φ ![-t, c j * (-t), f j (-t)] = 0 := by
      rw [← map_add, ← map_add]
      convert map_zero Φ using 2
      ext k; fin_cases k <;> simp [map_neg, hrel]; ring
    have hzero := (eq_zero_of_add_mem_three hπ hi₂.symm hj₂.symm hij (hΦ_i₂ _)
      ((hmem i hi₀ hi₁ hi₂ _).mpr ⟨rfl, rfl⟩)
      ((hmem j hj₀ hj₁ hj₂ _).mpr ⟨rfl, rfl⟩) hsum).2.1
    exact congrFun (Φ.injective (hzero.trans (map_zero Φ).symm)) 0
  have hf_three_inj : ∀ i j l, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ →
      l ≠ i₀ → l ≠ i₁ → l ≠ i₂ → i ≠ j → i ≠ l → j ≠ l →
      Function.Injective (fun t ↦ f i ((c j - c l) * t) + f j ((c l - c i) * t) +
        f l ((c i - c j) * t)) := by
    intro i j l hi₀ hi₁ hi₂ hj₀ hj₁ hj₂ hl₀ hl₁ hl₂ hij hil hjl
    let T : E →ₗ[F] E :=
      (f i).comp (Algebra.lmul F E (c j - c l)) +
      (f j).comp (Algebra.lmul F E (c l - c i)) +
      (f l).comp (Algebra.lmul F E (c i - c j))
    change Function.Injective T
    rw [injective_iff_map_eq_zero]
    intro t ht
    have hsum : Φ ![(c j - c l) * t, c i * ((c j - c l) * t), f i ((c j - c l) * t)] +
        Φ ![(c l - c i) * t, c j * ((c l - c i) * t), f j ((c l - c i) * t)] +
        Φ ![(c i - c j) * t, c l * ((c i - c j) * t), f l ((c i - c j) * t)] = 0 := by
      rw [← map_add, ← map_add]
      convert map_zero Φ using 2
      ext k; fin_cases k
      · dsimp; ring
      · dsimp; ring
      · exact ht
    have hzero := (eq_zero_of_add_mem_three hπ hij hil hjl
      ((hmem i hi₀ hi₁ hi₂ _).mpr ⟨rfl, rfl⟩)
      ((hmem j hj₀ hj₁ hj₂ _).mpr ⟨rfl, rfl⟩)
      ((hmem l hl₀ hl₁ hl₂ _).mpr ⟨rfl, rfl⟩) hsum).1
    have hprod : (c j - c l) * t = 0 := congrFun (Φ.injective (hzero.trans (map_zero Φ).symm)) 0
    exact (mul_eq_zero.mp hprod).resolve_left
      (sub_ne_zero.mpr (hc_inj j l hj₀ hj₁ hj₂ hl₀ hl₁ hl₂ hjl))
  refine ⟨by simp [g, hfi₃, Module.End.one_eq_id],
    hf_inj,
    fun i hi₀ hi₁ hi₂ ↦ PaperLib.LinearMap.traceAdjoint_injective (hf_inj i hi₀ hi₁ hi₂),
    hf_sub_inj, ?_, ?_, ?_⟩
  · intro i j hi₀ hi₁ hi₂ hj₀ hj₁ hj₂ hij
    have hTadj : (f i - f j).traceAdjoint = g i - g j := by simp [g]
    have hinj := PaperLib.LinearMap.traceAdjoint_injective
      (hf_sub_inj i j hi₀ hi₁ hi₂ hj₀ hj₁ hj₂ hij)
    rw [hTadj] at hinj
    exact hinj
  · intro i j hi₀ hi₁ hi₂ hj₀ hj₁ hj₂ hij
    let T : E →ₗ[F] E :=
      (f i).comp (Algebra.lmul F E (c j)) - (f j).comp (Algebra.lmul F E (c i))
    have hTadj : T.traceAdjoint =
        (Algebra.lmul F E (c j)).comp (g i) - (Algebra.lmul F E (c i)).comp (g j) := by
      simp only [T, g, traceAdjoint_sub, traceAdjoint_comp,
        PaperLib.LinearMap.traceAdjoint_lmul]
    have hTinj : Function.Injective T := fun t₁ t₂ ht ↦
      hf_mul_inj i j hi₀ hi₁ hi₂ hj₀ hj₁ hj₂ hij
        (by simpa [T, Algebra.coe_lmul_eq_mul, mul_apply'] using ht)
    have hinj := PaperLib.LinearMap.traceAdjoint_injective hTinj
    rw [hTadj] at hinj
    intro t₁ t₂ ht
    exact hinj (by simpa [Algebra.coe_lmul_eq_mul, mul_apply'] using ht)
  · intro i j l hi₀ hi₁ hi₂ hj₀ hj₁ hj₂ hl₀ hl₁ hl₂ hij hil hjl
    let T : E →ₗ[F] E :=
      (f i).comp (Algebra.lmul F E (c j - c l)) +
      (f j).comp (Algebra.lmul F E (c l - c i)) +
      (f l).comp (Algebra.lmul F E (c i - c j))
    have hTadj : T.traceAdjoint =
        (Algebra.lmul F E (c j - c l)).comp (g i) +
        (Algebra.lmul F E (c l - c i)).comp (g j) +
        (Algebra.lmul F E (c i - c j)).comp (g l) := by
      simp only [T, g, traceAdjoint_add, traceAdjoint_comp,
        PaperLib.LinearMap.traceAdjoint_lmul]
    have hTinj : Function.Injective T := fun t₁ t₂ ht ↦
      hf_three_inj i j l hi₀ hi₁ hi₂ hj₀ hj₁ hj₂ hl₀ hl₁ hl₂ hij hil hjl
        (by simp only [T, Algebra.coe_lmul_eq_mul] at ht; exact ht)
    have hinj := PaperLib.LinearMap.traceAdjoint_injective hTinj
    rw [hTadj] at hinj
    intro t₁ t₂ ht
    exact hinj ht

private lemma det_fin_three_e2 {E : Type*} [Field E] (x c₁ g₁ c₂ g₂ : E) :
    Matrix.det (Matrix.of ![![0, 0, 1], ![x, c₁ * x, g₁], ![x, c₂ * x, g₂]]) =
      x * x * (c₂ - c₁) := by
  rw [Matrix.det_fin_three]; simp; ring

private lemma det_fin_three_e0 {E : Type*} [Field E] (x c₁ g₁ c₂ g₂ : E) :
    Matrix.det (Matrix.of ![![1, 0, 0], ![x, c₁ * x, g₁], ![x, c₂ * x, g₂]]) =
      x * (c₁ * g₂ - c₂ * g₁) := by
  rw [Matrix.det_fin_three]; simp; ring

private lemma det_fin_three_e1 {E : Type*} [Field E] (x c₁ g₁ c₂ g₂ : E) :
    Matrix.det (Matrix.of ![![0, 1, 0], ![x, c₁ * x, g₁], ![x, c₂ * x, g₂]]) =
      x * (g₁ - g₂) := by
  rw [Matrix.det_fin_three]; simp; ring

private lemma det_fin_three_three {E : Type*} [Field E] (x c₀ g₀ c₁ g₁ c₂ g₂ : E) :
    Matrix.det (Matrix.of ![![x, c₀ * x, g₀], ![x, c₁ * x, g₁], ![x, c₂ * x, g₂]]) =
      -(x * x * ((c₁ - c₂) * g₀ + (c₂ - c₀) * g₁ + (c₀ - c₁) * g₂)) := by
  rw [Matrix.det_fin_three]; simp; ring

/-- **Planar arc induced by the trace-adjoint family**: for any `x ≠ 0` in `E`, the projective
points `[0 : 0 : 1]`, `[1 : 0 : 0]`, `[0 : 1 : 0]`, and `[x : c i * x : g i x]` (`i ∉ {i₀, i₁, i₂}`)
form a planar arc of cardinality `Fintype.card ι` in `ℙ E (Fin 3 → E)`. -/
theorem planarArc_of_traceAdjoint
    {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) {i₀ i₁ i₂ : ι} (hi₀₁ : i₀ ≠ i₁) (hi₀₂ : i₀ ≠ i₂)
    (hi₁₂ : i₁ ≠ i₂) (c : ι → E) (g : ι → (E →ₗ[F] E))
    (hc_ne : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → c i ≠ 0)
    (hc_inj : ∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j → c i ≠ c j)
    (hg_inj : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → Function.Injective (g i))
    (hg_mul_inj : ∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j →
      Function.Injective (fun t ↦ c j * g i t - c i * g j t))
    (hg_sub_inj : ∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j →
      Function.Injective (fun t ↦ g i t - g j t))
    (hg_three_inj : ∀ i j l, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ →
      l ≠ i₀ → l ≠ i₁ → l ≠ i₂ → i ≠ j → i ≠ l → j ≠ l →
      Function.Injective (fun t ↦ (c j - c l) * g i t + (c l - c i) * g j t +
        (c i - c j) * g l t))
    {x : E} (hx : x ≠ 0) :
    let v : ι → Fin 3 → E := fun i ↦
      if i = i₀ then ![0, 0, 1]
      else if i = i₁ then ![1, 0, 0]
      else if i = i₂ then ![0, 1, 0]
      else ![x, c i * x, g i x]
    ∃ hv : ∀ i, v i ≠ 0,
      let p : ι → ℙ E (Fin 3 → E) := fun i ↦ mk E (v i) (hv i)
      IsPlanarArc (Set.range p) ∧ (Set.range p).ncard = Fintype.card ι := by
  intro v
  have hv_i₀ : v i₀ = ![0, 0, 1] := by simp [v]
  have hv_i₁ : v i₁ = ![1, 0, 0] := by simp [v, hi₀₁.symm]
  have hv_i₂ : v i₂ = ![0, 1, 0] := by simp [v, hi₀₂.symm, hi₁₂.symm]
  have hv_other : ∀ {k}, k ≠ i₀ → k ≠ i₁ → k ≠ i₂ → v k = ![x, c k * x, g k x] :=
    fun h0 h1 h2 ↦ by simp [v, h0, h1, h2]
  have hv : ∀ i, v i ≠ 0 := fun i ↦ by
    by_cases h0 : i = i₀
    · rw [h0, hv_i₀]; exact fun h ↦ one_ne_zero (congrFun h 2)
    · by_cases h1 : i = i₁
      · rw [h1, hv_i₁]; exact fun h ↦ one_ne_zero (congrFun h 0)
      · by_cases h2 : i = i₂
        · rw [h2, hv_i₂]; exact fun h ↦ one_ne_zero (congrFun h 1)
        · intro hveq
          rw [hv_other h0 h1 h2] at hveq
          exact hx (by simpa using congrFun hveq 0)
  let rk : ι → ℕ := fun i ↦
    if i = i₀ then 0 else if i = i₁ then 1 else if i = i₂ then 2 else 3
  have hrk_i₀ : rk i₀ = 0 := by simp [rk]
  have hrk_i₁ : rk i₁ = 1 := by simp [rk, hi₀₁.symm]
  have hrk_i₂ : rk i₂ = 2 := by simp [rk, hi₀₂.symm, hi₁₂.symm]
  have hrk_other : ∀ {k}, k ≠ i₀ → k ≠ i₁ → k ≠ i₂ → rk k = 3 :=
    fun h0 h1 h2 ↦ by simp [rk, h0, h1, h2]
  have hrk_sorted : ∀ a b d : ι, a ≠ b → a ≠ d → b ≠ d → rk a ≤ rk b → rk b ≤ rk d →
      LinearIndependent E ![v a, v b, v d] := by
    intro a b d hab had hbd hrb hrd
    apply linearIndependent_of_det_fin_three_ne_zero
    by_cases ha0 : a = i₀
    · have hb0 : b ≠ i₀ := fun h ↦ hab (ha0.trans h.symm)
      have hd0 : d ≠ i₀ := fun h ↦ had (ha0.trans h.symm)
      by_cases hb1 : b = i₁
      · have hd1 : d ≠ i₁ := fun h ↦ hbd (hb1.trans h.symm)
        by_cases hd2 : d = i₂
        · rw [ha0, hb1, hd2, hv_i₀, hv_i₁, hv_i₂, Matrix.det_fin_three]
          simp
        · rw [ha0, hb1, hv_i₀, hv_i₁, hv_other hd0 hd1 hd2, Matrix.det_fin_three]
          simp [hx, hc_ne d hd0 hd1 hd2]
      · by_cases hb2 : b = i₂
        · have hd1 : d ≠ i₁ := fun h ↦ by rw [hb2, hrk_i₂, h, hrk_i₁] at hrd; omega
          have hd2 : d ≠ i₂ := fun h ↦ hbd (hb2.trans h.symm)
          rw [ha0, hb2, hv_i₀, hv_i₂, hv_other hd0 hd1 hd2, Matrix.det_fin_three]
          simp [hx]
        · have hd1 : d ≠ i₁ := fun h ↦ by rw [hrk_other hb0 hb1 hb2, h, hrk_i₁] at hrd; omega
          have hd2 : d ≠ i₂ := fun h ↦ by rw [hrk_other hb0 hb1 hb2, h, hrk_i₂] at hrd; omega
          have hcd : c d - c b ≠ 0 := sub_ne_zero.mpr (hc_inj d b hd0 hd1 hd2 hb0 hb1 hb2 hbd.symm)
          rw [ha0, hv_i₀, hv_other hb0 hb1 hb2, hv_other hd0 hd1 hd2, det_fin_three_e2]
          exact mul_ne_zero (mul_ne_zero hx hx) hcd
    · have hb0 : b ≠ i₀ := fun h ↦ by
        rw [h, hrk_i₀] at hrb
        by_cases ha1 : a = i₁
        · rw [ha1, hrk_i₁] at hrb; omega
        · by_cases ha2 : a = i₂
          · rw [ha2, hrk_i₂] at hrb; omega
          · rw [hrk_other ha0 ha1 ha2] at hrb; omega
      have hd0 : d ≠ i₀ := fun h ↦ by
        rw [h, hrk_i₀] at hrd
        by_cases ha1 : a = i₁
        · rw [ha1, hrk_i₁] at hrb; omega
        · by_cases ha2 : a = i₂
          · rw [ha2, hrk_i₂] at hrb; omega
          · rw [hrk_other ha0 ha1 ha2] at hrb; omega
      by_cases ha1 : a = i₁
      · have hb1 : b ≠ i₁ := fun h ↦ hab (ha1.trans h.symm)
        have hd1 : d ≠ i₁ := fun h ↦ had (ha1.trans h.symm)
        by_cases hb2 : b = i₂
        · have hd2 : d ≠ i₂ := fun h ↦ hbd (hb2.trans h.symm)
          have hgx : g d x ≠ 0 := fun h ↦ hx ((hg_inj d hd0 hd1 hd2) (by simpa using h))
          rw [ha1, hb2, hv_i₁, hv_i₂, hv_other hd0 hd1 hd2, Matrix.det_fin_three]
          simp [hgx]
        · have hd2 : d ≠ i₂ := fun h ↦ by rw [hrk_other hb0 hb1 hb2, h, hrk_i₂] at hrd; omega
          have hmul : c b * g d x - c d * g b x ≠ 0 := by
            intro h
            have ht0 := hg_mul_inj d b hd0 hd1 hd2 hb0 hb1 hb2 hbd.symm
              (show c b * g d x - c d * g b x = c b * g d 0 - c d * g b 0 by simp [h])
            exact hx ht0
          rw [ha1, hv_i₁, hv_other hb0 hb1 hb2, hv_other hd0 hd1 hd2, det_fin_three_e0]
          exact mul_ne_zero hx hmul
      · by_cases ha2 : a = i₂
        · have hb1 : b ≠ i₁ := fun h ↦ by rw [ha2, hrk_i₂, h, hrk_i₁] at hrb; omega
          have hb2 : b ≠ i₂ := fun h ↦ hab (ha2.trans h.symm)
          have hd1 : d ≠ i₁ := fun h ↦ by
            rw [ha2, hrk_i₂] at hrb; rw [h, hrk_i₁] at hrd; omega
          have hd2 : d ≠ i₂ := fun h ↦ had (ha2.trans h.symm)
          have hsub : g b x - g d x ≠ 0 := by
            intro h
            exact hx ((hg_sub_inj b d hb0 hb1 hb2 hd0 hd1 hd2 hbd) (by simpa using h))
          rw [ha2, hv_i₂, hv_other hb0 hb1 hb2, hv_other hd0 hd1 hd2, det_fin_three_e1]
          exact mul_ne_zero hx hsub
        · have hb1 : b ≠ i₁ := fun h ↦ by rw [hrk_other ha0 ha1 ha2, h, hrk_i₁] at hrb; omega
          have hb2 : b ≠ i₂ := fun h ↦ by rw [hrk_other ha0 ha1 ha2, h, hrk_i₂] at hrb; omega
          have hd1 : d ≠ i₁ := fun h ↦ by
            rw [hrk_other ha0 ha1 ha2] at hrb; rw [h, hrk_i₁] at hrd; omega
          have hd2 : d ≠ i₂ := fun h ↦ by
            rw [hrk_other ha0 ha1 ha2] at hrb; rw [h, hrk_i₂] at hrd; omega
          have hthree : (c b - c d) * g a x + (c d - c a) * g b x + (c a - c b) * g d x ≠ 0 := by
            intro h
            exact hx ((hg_three_inj a b d ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 hab had hbd)
              (by simpa using h))
          rw [hv_other ha0 ha1 ha2, hv_other hb0 hb1 hb2, hv_other hd0 hd1 hd2,
            det_fin_three_three]
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hx hx) hthree)
  have hli_all : ∀ {a b d : ι}, a ≠ b → a ≠ d → b ≠ d → LinearIndependent E ![v a, v b, v d] := by
    intro a b d hab had hbd
    rcases le_total (rk a) (rk b) with hab_le | hba_le
    · rcases le_total (rk b) (rk d) with hbd_le | hdb_le
      · exact hrk_sorted a b d hab had hbd hab_le hbd_le
      · rcases le_total (rk a) (rk d) with had_le | hda_le
        · exact linearIndependent_three_swap12 (hrk_sorted a d b had hab hbd.symm had_le hdb_le)
        · exact linearIndependent_three_swap12
            (linearIndependent_three_swap01 (hrk_sorted d a b had.symm hbd.symm hab hda_le hab_le))
    · rcases le_total (rk a) (rk d) with had_le | hda_le
      · exact linearIndependent_three_swap01 (hrk_sorted b a d hab.symm hbd had hba_le had_le)
      · rcases le_total (rk b) (rk d) with hbd_le | hdb_le
        · exact linearIndependent_three_swap01
            (linearIndependent_three_swap12 (hrk_sorted b d a hbd hab.symm had.symm hbd_le hda_le))
        · exact linearIndependent_three_swap01
            (linearIndependent_three_swap12
              (linearIndependent_three_swap01
                (hrk_sorted d b a hbd.symm had.symm hab.symm hdb_le hba_le)))
  refine ⟨hv, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h₁₂ h₁₃ h₂₃ hmem
    obtain ⟨a, rfl⟩ := hp₁
    obtain ⟨b, rfl⟩ := hp₂
    obtain ⟨d, rfl⟩ := hp₃
    have hab : a ≠ b := fun h ↦ h₁₂ (by rw [h])
    have had : a ≠ d := fun h ↦ h₁₃ (by rw [h])
    have hbd : b ≠ d := fun h ↦ h₂₃ (by rw [h])
    have hsub := (Subspace.mem_submodule_iff _ (hv d)).mpr hmem
    rw [submodule_joinLine, submodule_mk, submodule_mk] at hsub
    obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hsub
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    have hzero := (Fintype.linearIndependent_iff.mp (hli_all hab had hbd)) ![α, β, -1] (by
      simp [Fin.sum_univ_three, hsum])
    exact absurd (hzero 2) (by norm_num)
  · have hinj : Function.Injective (fun i ↦ mk E (v i) (hv i)) := by
      intro a b heq
      by_contra hab
      obtain ⟨d, hd⟩ := exists_notMem_finset {a, b} (Finset.card_le_two.trans_lt (by omega))
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      obtain ⟨α, hα⟩ := (mk_eq_mk_iff' E (v a) (v b) (hv a) (hv b)).mp heq
      have hzero := (Fintype.linearIndependent_iff.mp
        (hli_all hab (Ne.symm hd.1) (Ne.symm hd.2))) ![1, -α, 0] (by
          simp [Fin.sum_univ_three, hα])
      exact one_ne_zero (hzero 0)
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

end PseudoArcCoords

end Projectivization

end PaperLib
