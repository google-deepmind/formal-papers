module

public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Haar Subspaces, Interpolation Unisolvency, Haar--Chebyshev Uniqueness, and Domain Obstructions

Finite-dimensional Haar subspaces of `C(X, ℝ)`, Lagrange interpolation and Vandermonde determinant
characterizations, Haar's Chebyshev uniqueness theorem (1918), and Mairhuber--Curtis obstructions on
the planar tripod and additive circle contrasted with `(2 * N + 1)`-dimensional real trigonometric
polynomial Haar subspaces.

## Main declarations

* `ContinuousMap.IsHaarSubspace`, `ContinuousMap.haarEvalLinearMap`, `ContinuousMap.haarMatrix`
* `ContinuousMap.isHaarSubspace_tfae`, `ContinuousMap.isHaarSubspace_polynomialDegreeLE`
* `ContinuousMap.isChebyshev_iff_isHaarSubspace`,
  `ContinuousMap.isChebyshev_iff_exists_isHaarSubspace`,
  `ContinuousMap.isChebyshev_polynomialDegreeLE`
* `ContinuousMap.planarTripod`, `ContinuousMap.isHaarSubspace_const_planarTripod`,
  `ContinuousMap.not_isHaarSubspace_planarTripod`, `ContinuousMap.not_isChebyshev_planarTripod`,
  `AddCircle.not_isHaarSubspace_even`, `AddCircle.not_isChebyshev_even`,
  `AddCircle.realTrigPolySubspace`, `AddCircle.isHaarSubspace_realTrigPolySubspace`,
  `AddCircle.isChebyshev_realTrigPolySubspace`

## References

* Anatoly Serdyuk, Tetiana Stepaniuk, *Uniform approximations by Fourier sums on the sets of
  convolutions of periodic functions of high smoothness*, arXiv:2301.02017 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Function Metric Set Topology
open scoped Polynomial

namespace ContinuousMap

section HaarDefs
variable {X : Type*} [TopologicalSpace X]

/-- A linear subspace `V : Submodule ℝ C(X, ℝ)` is an **`n`-dimensional Haar subspace** on `X` if
`V` is linearly isomorphic to `Fin n → ℝ` and every nonzero `v ∈ V` is nonvanishing at least once on
every injective `n`-node family `x : Fin n → X`. -/
def IsHaarSubspace (V : Submodule ℝ C(X, ℝ)) (n : ℕ) : Prop :=
  Nonempty (V ≃ₗ[ℝ] (Fin n → ℝ)) ∧
    ∀ ⦃v : C(X, ℝ)⦄, v ∈ V → v ≠ 0 → ∀ ⦃x : Fin n → X⦄, Injective x → ∃ j : Fin n, v (x j) ≠ 0

/-- Definitional characterization of `ContinuousMap.IsHaarSubspace`. -/
theorem isHaarSubspace_def (V : Submodule ℝ C(X, ℝ)) (n : ℕ) :
    IsHaarSubspace V n ↔ Nonempty (V ≃ₗ[ℝ] (Fin n → ℝ)) ∧
      ∀ ⦃v : C(X, ℝ)⦄, v ∈ V → v ≠ 0 → ∀ ⦃x : Fin n → X⦄, Injective x → ∃ j, v (x j) ≠ 0 := Iff.rfl

/-- Implicit-binder equivalence characterizing `ContinuousMap.IsHaarSubspace`. -/
@[grind =] theorem isHaarSubspace_iff {V : Submodule ℝ C(X, ℝ)} {n : ℕ} :
    IsHaarSubspace V n ↔ Nonempty (V ≃ₗ[ℝ] (Fin n → ℝ)) ∧
      ∀ ⦃v : C(X, ℝ)⦄, v ∈ V → v ≠ 0 → ∀ ⦃x : Fin n → X⦄, Injective x → ∃ j, v (x j) ≠ 0 := Iff.rfl

/-- Every Haar subspace is finite-dimensional over `ℝ`. -/
theorem IsHaarSubspace.finiteDimensional {V : Submodule ℝ C(X, ℝ)} {n : ℕ}
    (hV : IsHaarSubspace V n) : FiniteDimensional ℝ V :=
  let ⟨⟨e⟩, _⟩ := hV; Module.Finite.equiv e.symm

/-- An `n`-dimensional Haar subspace has `Module.finrank ℝ V = n`. -/
theorem IsHaarSubspace.finrank_eq {V : Submodule ℝ C(X, ℝ)} {n : ℕ}
    (hV : IsHaarSubspace V n) : Module.finrank ℝ V = n :=
  let ⟨⟨e⟩, _⟩ := hV; by simpa using e.finrank_eq

/-- The dimension parameter `n` of a Haar subspace `V` is uniquely determined by `V`. -/
theorem IsHaarSubspace.eq_of_isHaarSubspace {V : Submodule ℝ C(X, ℝ)} {m n : ℕ}
    (hm : IsHaarSubspace V m) (hn : IsHaarSubspace V n) : m = n :=
  hm.finrank_eq.symm.trans hn.finrank_eq

@[simp, grind =] theorem isHaarSubspace_zero_iff {V : Submodule ℝ C(X, ℝ)} :
    IsHaarSubspace V 0 ↔ V = ⊥ := by
  refine ⟨fun ⟨⟨e⟩, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨LinearEquiv.ofSubsingleton _ _⟩, fun v hv hv0 ↦ ?_⟩⟩
  · rw [Submodule.eq_bot_iff]; exact fun v hv ↦
      congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨v, hv⟩) (e 0)))
  · rw [Submodule.mem_bot] at hv; exact (hv0 hv).elim

/-- The zero subspace `⊥ : Submodule ℝ C(X, ℝ)` is a `0`-dimensional Haar subspace. -/
@[grind .] theorem isHaarSubspace_bot : IsHaarSubspace (⊥ : Submodule ℝ C(X, ℝ)) 0 :=
  isHaarSubspace_zero_iff.mpr rfl

/-- If `v ∈ V` in an `n`-dimensional Haar subspace vanishes at `n` distinct nodes, then `v = 0`. -/
theorem IsHaarSubspace.eq_zero_of_forall_eval_eq_zero {V : Submodule ℝ C(X, ℝ)} {n : ℕ}
    (hV : IsHaarSubspace V n) {v : C(X, ℝ)} (hv : v ∈ V) {x : Fin n → X} (hx : Injective x)
    (hzero : ∀ j : Fin n, v (x j) = 0) : v = 0 := by
  by_contra hv0; obtain ⟨j, hj⟩ := hV.2 hv hv0 hx; exact hj (hzero j)

/-- **Root-counting bound for Haar subspaces**: every finite set `S` of zeros of a nonzero `v ∈ V`
in an `n`-dimensional Haar subspace satisfies `S.card < n`. -/
theorem IsHaarSubspace.card_roots_lt {V : Submodule ℝ C(X, ℝ)} {n : ℕ}
    (hV : IsHaarSubspace V n) {v : C(X, ℝ)} (hv : v ∈ V) (hv0 : v ≠ 0)
    (S : Finset X) (hS : ∀ x ∈ S, v x = 0) : S.card < n := by
  by_contra hge; push Not at hge
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hge : Fintype.card (Fin n) ≤ Fintype.card S)
  exact hv0 (hV.eq_zero_of_forall_eval_eq_zero hv (Subtype.val_injective.comp emb.injective)
    fun j ↦ hS (emb j).val (emb j).property)

/-- On any finite space `X`, an `n`-dimensional Haar subspace satisfies `n ≤ Fintype.card X`. -/
theorem IsHaarSubspace.le_card_of_fintype [Fintype X] {V : Submodule ℝ C(X, ℝ)} {n : ℕ}
    (hV : IsHaarSubspace V n) : n ≤ Fintype.card X := by
  have := hV.finiteDimensional
  let ev : V →ₗ[ℝ] (X → ℝ) := ⟨⟨fun v x ↦ v.val x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  simpa [hV.finrank_eq] using LinearMap.finrank_le_finrank_of_injective (f := ev)
    fun u w h ↦ Subtype.ext (ContinuousMap.ext (congrFun h))

/-- The **joint node evaluation linear map** `E_x : V →ₗ[ℝ] (Fin n → ℝ)` at `x : Fin n → X`. -/
def haarEvalLinearMap (V : Submodule ℝ C(X, ℝ)) {n : ℕ} (x : Fin n → X) : V →ₗ[ℝ] (Fin n → ℝ) :=
  ⟨⟨fun v j ↦ v.val (x j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Definitional equation for `ContinuousMap.haarEvalLinearMap`. -/
theorem haarEvalLinearMap_def (V : Submodule ℝ C(X, ℝ)) {n : ℕ} (x : Fin n → X) :
    ⇑(haarEvalLinearMap V x) = fun (v : V) (j : Fin n) ↦ v.val (x j) := rfl

@[simp, grind =] theorem haarEvalLinearMap_apply (V : Submodule ℝ C(X, ℝ)) {n : ℕ} (x : Fin n → X)
    (v : V) (j : Fin n) : haarEvalLinearMap V x v j = v.val (x j) := rfl

/-- The **generalized Vandermonde (Haar) matrix** `M_b(x) = (b k (x j))_{j, k}`. -/
def haarMatrix {n : ℕ} (b : Fin n → C(X, ℝ)) (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ b k (x j)

/-- Definitional equation for `ContinuousMap.haarMatrix`. -/
theorem haarMatrix_def {n : ℕ} (b : Fin n → C(X, ℝ)) (x : Fin n → X) :
    haarMatrix b x = Matrix.of fun j k ↦ b k (x j) := rfl

@[simp, grind =] theorem haarMatrix_apply {n : ℕ} (b : Fin n → C(X, ℝ)) (x : Fin n → X)
    (j k : Fin n) : haarMatrix b x j k = b k (x j) := rfl

/-- Matrix representation of `haarEvalLinearMap V x` in basis `b` and `Pi.basisFun ℝ (Fin n)`. -/
theorem toMatrix_haarEvalLinearMap {V : Submodule ℝ C(X, ℝ)} {n : ℕ}
    (b : Module.Basis (Fin n) ℝ V) (x : Fin n → X) :
    LinearMap.toMatrix b (Pi.basisFun ℝ (Fin n)) (haarEvalLinearMap V x) =
      haarMatrix (fun k ↦ (b k : C(X, ℝ))) x := by ext j k; simp [LinearMap.toMatrix_apply]

/-- Action of `haarMatrix` on coordinate vectors `b.equivFun v` equals joint node evaluation. -/
theorem haarMatrix_mulVec_equivFun {V : Submodule ℝ C(X, ℝ)} {n : ℕ}
    (b : Module.Basis (Fin n) ℝ V) (x : Fin n → X) (v : V) :
    (haarMatrix (fun k ↦ (b k : C(X, ℝ))) x).mulVec (b.equivFun v) = haarEvalLinearMap V x v := by
  ext j; have hval := congrArg (fun u : V ↦ u.val (x j)) (b.sum_equivFun v)
  simp only [Submodule.coe_sum, SetLike.val_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hval

/-- **Determinantal, evaluation, and Lagrange interpolation equivalences for Haar subspaces**
(`TFAE` form) for `V : Submodule ℝ C(X, ℝ)` equipped with `b : Module.Basis (Fin n) ℝ V`. -/
theorem isHaarSubspace_tfae {V : Submodule ℝ C(X, ℝ)} {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    List.TFAE [IsHaarSubspace V n,
      ∀ x : Fin n → X, Injective x → Bijective (haarEvalLinearMap V x),
      ∀ x : Fin n → X, Injective x → ∀ y : Fin n → ℝ, ∃! v : V, ∀ j : Fin n, v.val (x j) = y j,
      ∀ x : Fin n → X, Injective x → (haarMatrix (fun k ↦ (b k : C(X, ℝ))) x).det ≠ 0] := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (Fin n → ℝ) := by
    simp [Module.finrank_eq_card_basis b]
  tfae_have 1 → 2 := fun hV x hx ↦ by
    have hinj : Injective (haarEvalLinearMap V x) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; exact fun v hv ↦
        Subtype.ext (hV.eq_zero_of_forall_eval_eq_zero v.property hx (congrFun hv))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  tfae_have 2 → 3 := fun hbij x hx y ↦ by simpa [funext_iff] using (hbij x hx).existsUnique y
  tfae_have 3 → 2 := fun hex x hx ↦ by
    rw [Function.bijective_iff_existsUnique]; intro y; simpa [funext_iff] using hex x hx y
  tfae_have 2 → 4 := fun hbij x hx hdet0 ↦ by
    obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let v : V := b.equivFun.symm c
    have hv0 : v = 0 := (hbij x hx).1 <| by
      rw [← haarMatrix_mulVec_equivFun b x v, LinearEquiv.apply_symm_apply, hMc, map_zero]
    exact hc0 (by simpa only [v, LinearEquiv.apply_symm_apply] using
      (by rw [hv0, map_zero] : b.equivFun v = 0))
  tfae_have 4 → 1 := fun hdet ↦ ⟨⟨b.equivFun⟩, fun v hv hv0 x hx ↦ by
    by_contra hall; push Not at hall
    have hMc : (haarMatrix (fun k ↦ (b k : C(X, ℝ))) x).mulVec (b.equivFun ⟨v, hv⟩) = 0 := by
      rw [haarMatrix_mulVec_equivFun]; ext j; exact hall j
    exact hv0 <| congrArg Subtype.val <| b.equivFun.injective <|
      (Matrix.eq_zero_of_mulVec_eq_zero (hdet x hx) hMc).trans (map_zero _).symm⟩
  tfae_finish

/-- Evaluation-isomorphism characterization of Haar subspaces for a subspace with basis `b`. -/
theorem isHaarSubspace_iff_bijective_haarEvalLinearMap {V : Submodule ℝ C(X, ℝ)} {n : ℕ}
    (b : Module.Basis (Fin n) ℝ V) :
    IsHaarSubspace V n ↔ ∀ x : Fin n → X, Injective x → Bijective (haarEvalLinearMap V x) :=
  (isHaarSubspace_tfae b).out 1 2

/-- Lagrange interpolation characterization of Haar subspaces for a subspace with basis `b`. -/
theorem isHaarSubspace_iff_existsUnique_eval {V : Submodule ℝ C(X, ℝ)} {n : ℕ}
    (b : Module.Basis (Fin n) ℝ V) : IsHaarSubspace V n ↔
      ∀ x : Fin n → X, Injective x → ∀ y : Fin n → ℝ, ∃! v : V, ∀ j : Fin n, v.val (x j) = y j :=
  (isHaarSubspace_tfae b).out 1 3

/-- Generalized Vandermonde determinant characterization of Haar subspaces with basis `b`. -/
theorem isHaarSubspace_iff_det_haarMatrix_ne_zero {V : Submodule ℝ C(X, ℝ)} {n : ℕ}
    (b : Module.Basis (Fin n) ℝ V) : IsHaarSubspace V n ↔
      ∀ x : Fin n → X, Injective x → (haarMatrix (fun k ↦ (b k : C(X, ℝ))) x).det ≠ 0 :=
  (isHaarSubspace_tfae b).out 1 4
end HaarDefs

section PolynomialHaar
private lemma not_forall_eval_eq_zero_of_degree_le {𝕜 α : Type*} [Field 𝕜] {m : ℕ} {p : 𝕜[X]}
    (hp0 : p ≠ 0) (hdeg : p.degree ≤ (m : WithBot ℕ)) {f : α → 𝕜} (hf : Injective f)
    {x : Fin (m + 1) → α} (hx : Injective x) (hall : ∀ j : Fin (m + 1), p.eval (f (x j)) = 0) :
    False := by
  classical
  let S : Finset 𝕜 := Finset.univ.image (f ∘ x)
  have hS_card : S.card = m + 1 := by
    rw [Finset.card_image_of_injective Finset.univ (hf.comp hx), Finset.card_fin]
  have hS_roots : S.val ⊆ p.roots := fun r hr ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hr)
    exact (Polynomial.mem_roots hp0).mpr (hall j)
  have hcard_le : (S.card : WithBot ℕ) ≤ p.degree :=
    (WithBot.coe_le_coe.mpr (Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hS_roots))
      ).trans (Polynomial.card_roots hp0)
  have hle_m : ((m + 1 : ℕ) : WithBot ℕ) ≤ (m : WithBot ℕ) := hS_card ▸ hcard_le.trans hdeg
  exact Nat.not_succ_le_self m (WithBot.coe_le_coe.mp hle_m)

/-- For `a < b` in `ℝ` and `m : ℕ`, the degree-`≤ m` polynomial subspace on `Set.Icc a b` is an
`(m + 1)`-dimensional Haar subspace. -/
theorem isHaarSubspace_polynomialDegreeLE {a b : ℝ} (hab : a < b) (m : ℕ) :
    IsHaarSubspace ((Polynomial.degreeLE ℝ m).map
      (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).toLinearMap) (m + 1) := by
  let L : ℝ[X] →ₗ[ℝ] C(Set.Icc a b, ℝ) :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).toLinearMap
  have hL_inj : Injective L := fun p q hpq ↦ sub_eq_zero.mp <|
    Polynomial.eq_zero_of_infinite_isRoot _ <| (Set.Icc_infinite hab).mono fun t ht ↦ by
      have hsub : L (p - q) ⟨t, ht⟩ = 0 := by rw [map_sub, hpq, sub_self, zero_apply]
      simpa [L, Polynomial.IsRoot] using hsub
  refine ⟨⟨((Submodule.equivMapOfInjective L hL_inj (Polynomial.degreeLE ℝ m)).symm.trans
    (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE.symm)).trans
    (Polynomial.degreeLTEquiv ℝ (m + 1))⟩, ?_⟩
  rintro v ⟨p, hp_deg, rfl⟩ hv0 x hx; have hp0 : p ≠ 0 := by rintro rfl; exact hv0 (map_zero L)
  by_contra hall; push Not at hall
  exact not_forall_eval_eq_zero_of_degree_le hp0 (Polynomial.mem_degreeLE.mp hp_deg)
    Subtype.val_injective hx fun j ↦ by simpa [L] using hall j
end PolynomialHaar

section HaarChebyshev
private lemma exists_extend_injective_fin {X : Type*} [TopologicalSpace X]
    {V : Submodule ℝ C(X, ℝ)} {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι ≤ n) (x₀ : ι → X) (hx₀ : Injective x₀) :
    ∃ (e : ι ↪ Fin n) (x : Fin n → X), Injective x ∧ ∀ i : ι, x (e i) = x₀ i := by
  have hn_enat : (n : ENat) ≤ ENat.card X := by
    rcases finite_or_infinite X with hfin | _
    · have : Fintype X := Fintype.ofFinite X; have := Module.Finite.of_basis b
      let ev : V →ₗ[ℝ] (X → ℝ) := ⟨⟨fun f y ↦ f.val y, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have hn_le : n ≤ Fintype.card X := by
        simpa [Module.finrank_eq_card_basis b] using LinearMap.finrank_le_finrank_of_injective
          (f := ev) fun u w h ↦ Subtype.ext (ContinuousMap.ext (congrFun h))
      rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]; exact_mod_cast hn_le
    · simp
  let eqv := Fintype.equivFin ι
  let x_init : Fin (Fintype.card ι) ↪ X := ⟨x₀ ∘ eqv.symm, hx₀.comp eqv.symm.injective⟩
  obtain ⟨x_ext, hx_ext⟩ := Fin.Embedding.restrictSurjective_of_le_ENatCard hcard hn_enat x_init
  refine ⟨eqv.toEmbedding.trans (Fin.castLEEmb hcard), x_ext, x_ext.injective, fun i ↦ ?_⟩
  simpa [x_init] using congrArg (fun f : Fin (Fintype.card ι) ↪ X ↦ f (eqv i)) hx_ext

private lemma zero_mem_convexHull_extremalEval {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {V : Submodule ℝ C(X, ℝ)} {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {f v₀ : C(X, ℝ)} (hv₀_best : v₀ ∈ NormedSpace.metricProjSet (V : Set C(X, ℝ)) f)
    (hE_pos : 0 < ‖f - v₀‖) : (0 : Fin n → ℝ) ∈ convexHull ℝ
      ((fun x : {x : X // |f x - v₀ x| =
          ‖f - v₀‖} ↦ (if 0 ≤ f x.val - v₀ x.val then (1 : ℝ) else -1) •
        fun k : Fin n ↦ (b k : C(X, ℝ)) x.val) '' Set.univ) := by
  set E : ℝ := ‖f - v₀‖; let K : Set X := {x : X | |f x - v₀ x| = E}
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_abs.comp (f.continuous.sub v₀.continuous)) continuous_const).isCompact
  let σ : K → ℝ := fun x ↦ if 0 ≤ f x.val - v₀ x.val then 1 else -1
  have hσ_val (x : K) : f x.val - v₀ x.val = E * σ x := by
    have hx : |f x.val - v₀ x.val| = E := x.property; dsimp [σ]; split_ifs with hnonneg
    · rw [mul_one, ← hx, abs_of_nonneg hnonneg]
    · push Not at hnonneg; rw [mul_neg_one, ← hx, abs_of_neg hnonneg, neg_neg]
  have hσ_cont : Continuous σ := by
    rw [show σ = fun x : K ↦ (f x.val - v₀ x.val) / E by
      ext x; rw [hσ_val x, mul_div_cancel_left₀ _ hE_pos.ne']]
    exact ((f.continuous.sub v₀.continuous).comp continuous_subtypeVal).div_const E
  let φ : K → (Fin n → ℝ) := fun x ↦ σ x • fun k : Fin n ↦ (b k : C(X, ℝ)) x.val
  have hφ_cont : Continuous φ :=
    hσ_cont.smul (continuous_pi fun k ↦ (b k : C(X, ℝ)).continuous.comp continuous_subtypeVal)
  let Q : Set (Fin n → ℝ) := φ '' Set.univ; by_contra h0_not_mem
  obtain ⟨L, u, hL0, hLQ⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ Q)
    (isCompact_univ.image hφ_cont).convexHull.isClosed h0_not_mem
  rw [map_zero] at hL0; let c : Fin n → ℝ := fun k ↦ L (Pi.single k 1)
  have hL_eq (z : Fin n → ℝ) : L z = ∑ k : Fin n, c k * z k := by
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Pi.single k (z k) = z k • Pi.single (M := fun _ : Fin n ↦ ℝ) k 1 by
      ext j; simp [Pi.single_apply], L.map_smul, smul_eq_mul, mul_comm]
  let wV : V := ∑ k : Fin n, c k • b k; let w : C(X, ℝ) := wV.val
  have hprod_K (x : K) : E * u < (f x.val - v₀ x.val) * w x.val := by
    have hLx := hLQ (φ x) (subset_convexHull ℝ Q ⟨x, Set.mem_univ x, rfl⟩)
    have hsum : ∑ k : Fin n, c k * φ x k = σ x * w x.val := by
      have hw_eval : w x.val = ∑ k : Fin n, c k * (b k : C(X, ℝ)) x.val := by
        simp [w, wV]
      rw [hw_eval, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [φ]; ring
    rw [hL_eq, hsum] at hLx; rw [hσ_val x, mul_assoc]; exact mul_lt_mul_of_pos_left hLx hE_pos
  let U : Set X := {x : X | E * u / 2 < (f x - v₀ x) * w x}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((f.continuous.sub v₀.continuous).mul w.continuous)
  have hK_sub_U : K ⊆ U := fun x hx ↦ by
    have := hprod_K ⟨x, hx⟩; have : 0 < E * u := mul_pos hE_pos hL0; dsimp [U]; linarith
  set M : ℝ := ‖w‖ + 1; have hM_pos : 0 < M := by positivity
  obtain ⟨η, hη_pos, hUc_bound⟩ : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Uᶜ, |f x - v₀ x| ≤ E - η := by
    rcases Uᶜ.eq_empty_or_nonempty with hempty | hne
    · exact ⟨E / 2, half_pos hE_pos, fun x hx ↦ (hempty ▸ hx).elim⟩
    · obtain ⟨x₁, hx₁, hmax⟩ := hU_open.isClosed_compl.isCompact.exists_isMaxOn hne
        (continuous_abs.comp (f.continuous.sub v₀.continuous)).continuousOn
      have hx₁_lt : |f x₁ - v₀ x₁| < E := lt_of_le_of_ne
        (by simpa only [Real.norm_eq_abs, sub_apply] using
          (f - v₀).norm_coe_le_norm x₁) fun heq ↦ hx₁ (hK_sub_U heq)
      exact ⟨E - |f x₁ - v₀ x₁|, sub_pos.mpr hx₁_lt, fun x hx ↦ by
        have hle : |f x - v₀ x| ≤ |f x₁ - v₀ x₁| := hmax hx; linarith⟩
  let ε : ℝ := min (E * u / (2 * M ^ 2)) (η / (2 * M))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  refine (((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, V.zero_mem⟩).mp hv₀_best).2
    (v₀ + ε • w) (V.add_mem hv₀_best.1 (V.smul_mem ε wV.property))).not_gt
    ((ContinuousMap.norm_lt_iff _ hE_pos).mpr fun x_star ↦ ?_)
  rw [Real.norm_eq_abs, sub_apply, add_apply, smul_apply,
    smul_eq_mul]
  have hw_bound : |w x_star| ≤ M := by
    have := w.norm_coe_le_norm x_star; rw [Real.norm_eq_abs] at this; linarith
  have hfv_le : |f x_star - v₀ x_star| ≤ E := by
    simpa only [Real.norm_eq_abs, sub_apply] using (f - v₀).norm_coe_le_norm x_star
  by_cases hxU : x_star ∈ U
  · have hprod : E * u / 2 < (f x_star - v₀ x_star) * w x_star := hxU
    have hεM2 : ε * M ^ 2 ≤ E * u / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg M)).trans_eq
        (by field_simp [hM_pos.ne'])
    have hw_sq : (w x_star) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
    have hfv_sq : (f x_star - v₀ x_star) ^ 2 ≤ E ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hE_pos])
    have hεw2 : ε ^ 2 * (w x_star) ^ 2 ≤ ε ^ 2 * M ^ 2 :=
      mul_le_mul_of_nonneg_left hw_sq (sq_nonneg ε)
    simpa only [abs_of_pos hE_pos] using sq_lt_sq.mp
      (by nlinarith : (f x_star - (v₀ x_star + ε * w x_star)) ^ 2 < E ^ 2)
  · have hfv_eta : |f x_star - v₀ x_star| ≤ E - η := hUc_bound x_star hxU
    have hεw : |ε * w x_star| ≤ η / 2 := by
      rw [abs_mul, abs_of_pos hε_pos]
      exact (mul_le_mul (min_le_right _ _) hw_bound (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hM_pos.ne'])
    have htri : |f x_star - (v₀ x_star + ε * w x_star)| ≤
        |f x_star - v₀ x_star| + |ε * w x_star| := by
      simpa [sub_add_eq_sub_sub] using abs_sub (f x_star - v₀ x_star) (ε * w x_star)
    linarith

private lemma isChebyshev_of_isHaarSubspace_basis {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {V : Submodule ℝ C(X, ℝ)} {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (hHaar : IsHaarSubspace V n) : NormedSpace.IsChebyshev (V : Set C(X, ℝ)) := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  rw [NormedSpace.isChebyshev_iff_isProximinal_and_subsingleton]
  refine ⟨V.isProximinal_of_finiteDimensional, fun f v₁ hv₁ v₂ hv₂ ↦ ?_⟩; by_contra hne
  let v₀ : C(X, ℝ) := (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂
  have hv₀_best : v₀ ∈ NormedSpace.metricProjSet (V : Set C(X, ℝ)) f :=
    (NormedSpace.convex_metricProjSet (show Convex ℝ (V : Set C(X, ℝ)) from V.convex) f)
      hv₁ hv₂ (by positivity) (by positivity) (by norm_num)
  have hv_norm {u : C(X, ℝ)} (hu : u ∈ NormedSpace.metricProjSet (V : Set C(X, ℝ)) f) :
      ‖f - u‖ = ‖f - v₀‖ :=
    (NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp hu).2.trans
      (NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp hv₀_best).2.symm
  set E : ℝ := ‖f - v₀‖
  have hE_pos : 0 < E := by
    rcases eq_or_lt_of_le (norm_nonneg (f - v₀)) with h0 | hpos
    · exact (hne ((sub_eq_zero.mp (norm_eq_zero.mp ((hv_norm hv₁).trans h0.symm))).symm.trans
        (sub_eq_zero.mp (norm_eq_zero.mp ((hv_norm hv₂).trans h0.symm))))).elim
    · exact hpos
  obtain ⟨ι, _, z, w, hzQ, hz_aff, hw_pos, hw_sum, hw_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull (zero_mem_convexHull_extremalEval b hv₀_best hE_pos)
  have : Nonempty ι := by by_contra h; rw [not_nonempty_iff] at h; simp at hw_sum
  have hcard_le : Fintype.card ι ≤ n + 1 := by
    have h1 := hz_aff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ n := by
      simpa using (Submodule.finrank_le (vectorSpan ℝ (Set.range z)))
    omega
  let K : Set X := {x : X | |f x - v₀ x| = E}
  let σ : K → ℝ := fun x ↦ if 0 ≤ f x.val - v₀ x.val then 1 else -1
  let φ : K → (Fin n → ℝ) := fun x ↦ σ x • fun k : Fin n ↦ (b k : C(X, ℝ)) x.val
  have hz_mem (i : ι) : ∃ y : K, φ y = z i := by obtain ⟨y, _, hy⟩ := hzQ ⟨i, rfl⟩; exact ⟨y, hy⟩
  choose y hy using hz_mem
  have hy_inj : Injective (fun i : ι ↦ (y i).val) := fun i₁ i₂ hyy ↦
    hz_aff.injective ((hy i₁).symm.trans ((congrArg φ (Subtype.ext hyy)).trans (hy i₂)))
  have hcard_eq : Fintype.card ι = n + 1 := by
    by_contra hne_card
    obtain ⟨emb, x, hx_inj, hx_eq⟩ :=
      exists_extend_injective_fin b (by omega) (fun i ↦ (y i).val) hy_inj
    classical
    let α : Fin n → ℝ := fun j ↦
      if hj : j ∈ Set.range emb then w hj.choose * σ (y hj.choose) else 0
    have hα_ne : α ≠ 0 := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›; intro hα0
      have hval : α (emb i₀) = 0 := congrFun hα0 (emb i₀)
      have hmem : emb i₀ ∈ Set.range emb := ⟨i₀, rfl⟩
      simp only [α, hmem, dite_true] at hval; rw [emb.injective hmem.choose_spec] at hval
      exact mul_ne_zero (hw_pos i₀).ne' (by dsimp [σ]; split_ifs <;> norm_num) hval
    have hvecMul : Matrix.vecMul α (haarMatrix (fun k ↦ (b k : C(X, ℝ))) x) = 0 := by
      ext k
      have hcomb_k : ∑ i : ι, w i * (σ (y i) * (b k : C(X, ℝ)) (y i).val) = 0 := by
        have hk := congrFun hw_comb k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        rw [← hk]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hyi := congrFun (hy i) k; dsimp [φ] at hyi; rw [← hyi]
      have hsum_eq : ∑ j : Fin n, α j * (b k : C(X, ℝ)) (x j) =
          ∑ i : ι, w i * (σ (y i) * (b k : C(X, ℝ)) (y i).val) := by
        symm; refine Fintype.sum_of_injective emb emb.injective _ _
          (fun j hj ↦ by simp only [α, hj, dite_false, zero_mul]) fun i ↦ ?_
        have hmem : emb i ∈ Set.range emb := ⟨i, rfl⟩
        simp only [α, hmem, dite_true]; rw [emb.injective hmem.choose_spec, hx_eq i, mul_assoc]
      simpa [Matrix.vecMul, dotProduct, haarMatrix_apply] using hsum_eq.trans hcomb_k
    exact hα_ne (Matrix.eq_zero_of_vecMul_eq_zero
      ((isHaarSubspace_iff_det_haarMatrix_ne_zero b).mp hHaar x hx_inj) hvecMul)
  have hagree (i : ι) : v₁ (y i).val = v₂ (y i).val := by
    set p : X := (y i).val; have hpK : |f p - v₀ p| = E := (y i).property
    have hσp : σ (y i) * (f p - v₀ p) = E := by
      dsimp [σ]; split_ifs with hnonneg
      · rw [one_mul, ← hpK, abs_of_nonneg hnonneg]
      · push Not at hnonneg; rw [neg_one_mul, ← hpK, abs_of_neg hnonneg]
    have hσ_abs : |σ (y i)| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have h_le (u : C(X, ℝ)) (hu : ‖f - u‖ = E) : σ (y i) * (f p - u p) ≤ E :=
      (le_abs_self _).trans <| by
        rw [abs_mul, hσ_abs, one_mul, ← hu]
        simpa only [Real.norm_eq_abs, sub_apply] using (f - u).norm_coe_le_norm p
    have h1_le := h_le v₁ (hv_norm hv₁); have h2_le := h_le v₂ (hv_norm hv₂)
    have hmid : σ (y i) * (f p - v₀ p) =
        (1 / 2 : ℝ) * (σ (y i) * (f p - v₁ p)) + (1 / 2 : ℝ) * (σ (y i) * (f p - v₂ p)) := by
      change σ (y i) * (f p - ((1 / 2 : ℝ) * v₁ p + (1 / 2 : ℝ) * v₂ p)) = _; ring
    have h12 : σ (y i) * (f p - v₁ p) = σ (y i) * (f p - v₂ p) := by linarith
    have hσ_ne : σ (y i) ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
    linarith [mul_left_cancel₀ hσ_ne h12]
  have hcard_le' : Fintype.card (Fin n) ≤ Fintype.card ι := by
    rw [Fintype.card_fin, hcard_eq]; exact Nat.le_succ n
  obtain ⟨emb_n⟩ := Function.Embedding.nonempty_of_card_le hcard_le'
  exact hne <| sub_eq_zero.mp <| hHaar.eq_zero_of_forall_eval_eq_zero (V.sub_mem hv₁.1 hv₂.1)
    (hy_inj.comp emb_n.injective) fun j ↦ sub_eq_zero.mpr (hagree (emb_n j))

private lemma isHaarSubspace_of_isChebyshev_basis {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {V : Submodule ℝ C(X, ℝ)} {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (hCheb : NormedSpace.IsChebyshev (V : Set C(X, ℝ))) : IsHaarSubspace V n := by
  refine ⟨⟨b.equivFun⟩, fun v hv hv0 x hx ↦ ?_⟩; by_contra hall; push Not at hall
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let v₀ : C(X, ℝ) := ‖v‖⁻¹ • v; have hv₀_mem : v₀ ∈ V := V.smul_mem ‖v‖⁻¹ hv
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm_pos),
      inv_mul_cancel₀ hv_norm_pos.ne']
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hv₀_eval (j : Fin n) : v₀ (x j) = 0 := by simp [v₀, hall j]
  have hdet0 : (haarMatrix (fun k ↦ (b k : C(X, ℝ))) x).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨b.equivFun ⟨v₀, hv₀_mem⟩,
      fun hc0 ↦ hv₀_ne (congrArg Subtype.val (b.equivFun.injective (hc0.trans (map_zero _).symm))),
      by rw [haarMatrix_mulVec_equivFun]; ext j; exact hv₀_eval j⟩
  obtain ⟨α, hα_ne, hα_vec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  have hα_ann (w : C(X, ℝ)) (hw : w ∈ V) : ∑ j : Fin n, α j * w (x j) = 0 := by
    have hdot := Matrix.dotProduct_mulVec α (haarMatrix (fun k ↦ (b k : C(X, ℝ))) x)
      (b.equivFun ⟨w, hw⟩)
    have h1 : ∑ j : Fin n, α j * ((haarMatrix (fun k ↦ (b k : C(X, ℝ))) x).mulVec
        (b.equivFun ⟨w, hw⟩) j) = 0 := by simpa [dotProduct, hα_vec] using hdot
    rwa [haarMatrix_mulVec_equivFun] at h1
  have hx_closedEmb : IsClosedEmbedding x :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology hx
      fun s _ ↦ (s.toFinite.image x).isClosed
  let g₀ : C(Fin n, ℝ) := ⟨fun j ↦ if 0 ≤ α j then 1 else -1, continuous_of_discreteTopology⟩
  obtain ⟨g, hg_Icc, hg_ext⟩ :=
    ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding g₀ (t := Set.Icc (-1 : ℝ) 1)
      (fun j ↦ by change (if 0 ≤ α j then (1 : ℝ) else -1) ∈ Set.Icc (-1) 1; split_ifs <;>
        constructor <;> norm_num) ⟨0, by norm_num⟩ hx_closedEmb
  let abs_v₀ : C(X, ℝ) := ⟨fun y ↦ |v₀ y|, continuous_abs.comp v₀.continuous⟩
  let f : C(X, ℝ) := g * (1 - abs_v₀)
  have hf_upper (t : ℝ) (ht : |t| ≤ 1) : ‖f - t • v₀‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]; intro y; rw [Real.norm_eq_abs]
    have hv₀_y : |v₀ y| ≤ 1 := by
      simpa only [Real.norm_eq_abs, hv₀_norm] using v₀.norm_coe_le_norm y
    have hnonneg : 0 ≤ 1 - |v₀ y| := sub_nonneg.mpr hv₀_y
    calc |g y * (1 - |v₀ y|) - t * v₀ y|
        ≤ |g y * (1 - |v₀ y|)| + |t * v₀ y| := abs_sub _ _
      _ = |g y| * (1 - |v₀ y|) + |t| * |v₀ y| := by rw [abs_mul, abs_of_nonneg hnonneg, abs_mul]
      _ ≤ 1 * (1 - |v₀ y|) + 1 * |v₀ y| :=
          add_le_add (mul_le_mul_of_nonneg_right (abs_le.mpr (hg_Icc y)) hnonneg)
            (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
      _ = 1 := by ring
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, α j ≠ 0 := Function.ne_iff.mp hα_ne
  have hsum_α_pos : 0 < ∑ j : Fin n, |α j| :=
    Finset.sum_pos' (fun j _ ↦ abs_nonneg (α j)) ⟨j₀, Finset.mem_univ j₀, abs_pos.mpr hj₀⟩
  have hf_lower (w : C(X, ℝ)) (hw : w ∈ V) : 1 ≤ ‖f - w‖ := by
    have hsum_eq : ∑ j : Fin n, |α j| = ∑ j : Fin n, α j * (f (x j) - w (x j)) := by
      have hsplit : ∑ j : Fin n, α j * (f (x j) - w (x j)) =
          ∑ j : Fin n, α j * f (x j) - ∑ j : Fin n, α j * w (x j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ mul_sub (α j) (f (x j)) (w (x j))
      rw [hsplit, hα_ann w hw, sub_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfx : f (x j) = if 0 ≤ α j then 1 else -1 := by
        simpa [f, abs_v₀, g₀, hv₀_eval j] using congrFun hg_ext j
      rw [hfx]; split_ifs with hnonneg
      · rw [mul_one, abs_of_nonneg hnonneg]
      · push Not at hnonneg; rw [mul_neg_one, abs_of_neg hnonneg]
    have hsum_le : ∑ j : Fin n, α j * (f (x j) - w (x j)) ≤ (∑ j : Fin n, |α j|) * ‖f - w‖ := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs, sub_apply] using
          (f - w).norm_coe_le_norm (x j)) (abs_nonneg _)
    exact le_of_mul_le_mul_left (by linarith : (∑ j : Fin n, |α j|) * 1 ≤ _) hsum_α_pos
  have hf0_le : ‖f - 0‖ ≤ 1 := by simpa using hf_upper 0 (by norm_num)
  have hfv₀_le : ‖f - v₀‖ ≤ 1 := by simpa using hf_upper 1 (by norm_num)
  have h0_best : (0 : C(X, ℝ)) ∈ NormedSpace.metricProjSet (V : Set C(X, ℝ)) f :=
    (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, V.zero_mem⟩).mpr
      ⟨V.zero_mem, fun z hz ↦ hf0_le.trans (hf_lower z hz)⟩
  have hv₀_best : v₀ ∈ NormedSpace.metricProjSet (V : Set C(X, ℝ)) f :=
    (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, V.zero_mem⟩).mpr
      ⟨hv₀_mem, fun z hz ↦ hfv₀_le.trans (hf_lower z hz)⟩
  exact hv₀_ne ((NormedSpace.isChebyshev_iff_isProximinal_and_subsingleton.mp hCheb).2 f
    hv₀_best h0_best)

/-- **Haar's Chebyshev uniqueness theorem** (basis-indexed dimension form): on a compact Hausdorff
space `X`, `V : Submodule ℝ C(X, ℝ)` with basis `b : Module.Basis (Fin n) ℝ V` is Chebyshev in
`C(X, ℝ)` if and only if `V` is an `n`-dimensional Haar subspace on `X`. -/
theorem isChebyshev_iff_isHaarSubspace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {V : Submodule ℝ C(X, ℝ)} {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    NormedSpace.IsChebyshev (V : Set C(X, ℝ)) ↔ IsHaarSubspace V n :=
  ⟨isHaarSubspace_of_isChebyshev_basis b, isChebyshev_of_isHaarSubspace_basis b⟩

/-- **Haar's Chebyshev uniqueness theorem** (dimension-free finite-dimensional form): on a compact
Hausdorff space `X`, a finite-dimensional subspace `V : Submodule ℝ C(X, ℝ)` is Chebyshev in
`C(X, ℝ)` if and only if `V` is an `n`-dimensional Haar subspace on `X` for some `n : ℕ`. -/
theorem isChebyshev_iff_exists_isHaarSubspace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] :
    NormedSpace.IsChebyshev (V : Set C(X, ℝ)) ↔ ∃ n : ℕ, IsHaarSubspace V n := by
  rw [isChebyshev_iff_isHaarSubspace (Module.finBasis ℝ V)]
  exact ⟨fun h ↦ ⟨Module.finrank ℝ V, h⟩, fun ⟨n, hn⟩ ↦ hn.finrank_eq ▸ hn⟩

/-- **Chebyshev uniqueness of best uniform polynomial approximation** on `Set.Icc a b` (`a < b`). -/
theorem isChebyshev_polynomialDegreeLE {a b : ℝ} (hab : a < b) (m : ℕ) :
    NormedSpace.IsChebyshev (((Polynomial.degreeLE ℝ m).map
      (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).toLinearMap :
        Submodule ℝ C(Set.Icc a b, ℝ)) : Set C(Set.Icc a b, ℝ)) := by
  have hHaar := isHaarSubspace_polynomialDegreeLE hab m
  have := hHaar.finiteDimensional
  exact (isChebyshev_iff_exists_isHaarSubspace _).mpr ⟨m + 1, hHaar⟩
end HaarChebyshev

section PlanarTripod
private lemma not_isHaarSubspace_of_continuous_det_neg {X : Type*} [TopologicalSpace X] {n : ℕ}
    {V : Submodule ℝ C(X, ℝ)} (hHaar : IsHaarSubspace V n) (xPath : ℝ → Fin n → X)
    (hx_cont : ∀ j : Fin n, Continuous (fun s : ℝ ↦ xPath s j))
    (hx_inj : ∀ s ∈ Set.Icc (0 : ℝ) 1, Injective (xPath s))
    {σ : Equiv.Perm (Fin n)} (hsign : Equiv.Perm.sign σ = -1)
    (hswap : xPath 1 = xPath 0 ∘ σ) : False := by
  let b : Module.Basis (Fin n) ℝ V := Module.Basis.ofEquivFun hHaar.1.some
  have hdet_ne := (isHaarSubspace_iff_det_haarMatrix_ne_zero b).mp hHaar
  let G : ℝ → ℝ := fun s ↦ (haarMatrix (fun k ↦ (b k : C(X, ℝ))) (xPath s)).det
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    (Continuous.matrix_det <| continuous_matrix fun j k ↦
      (b k : C(X, ℝ)).continuous.comp (hx_cont j)).continuousOn
  have hG1 : G 1 = -G 0 := by
    have hsub : haarMatrix (fun k ↦ (b k : C(X, ℝ))) (xPath 1) =
        (haarMatrix (fun k ↦ (b k : C(X, ℝ))) (xPath 0)).submatrix σ id := by ext j k; simp [hswap]
    dsimp [G]; rw [hsub, Matrix.det_permute, hsign]; simp
  by_cases hle : G 0 ≤ 0
  · obtain ⟨s, hs, hGs⟩ := intermediate_value_Icc zero_le_one hG_cont
      (by rw [hG1]; constructor <;> linarith : (0 : ℝ) ∈ Set.Icc (G 0) (G 1))
    exact hdet_ne (xPath s) (hx_inj s hs) hGs
  · obtain ⟨s, hs, hGs⟩ := intermediate_value_Icc' zero_le_one hG_cont
      (by rw [hG1]; constructor <;> linarith : (0 : ℝ) ∈ Set.Icc (G 1) (G 0))
    exact hdet_ne (xPath s) (hx_inj s hs) hGs

/-- The compact **planar tripod** `Y ⊆ ℝ × ℝ`: the union of the three unit line segments from
`(0, 0)` to `(1, 0)`, `(0, 1)`, and `(-1, 0)`. -/
def planarTripod : Set (ℝ × ℝ) :=
  {(s, (0 : ℝ)) | s ∈ Set.Icc (0 : ℝ) 1} ∪
    {((0 : ℝ), s) | s ∈ Set.Icc (0 : ℝ) 1} ∪ {(-s, (0 : ℝ)) | s ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equation for `ContinuousMap.planarTripod`. -/
theorem planarTripod_def : planarTripod = {(s, (0 : ℝ)) | s ∈ Set.Icc (0 : ℝ) 1} ∪
    {((0 : ℝ), s) | s ∈ Set.Icc (0 : ℝ) 1} ∪ {(-s, (0 : ℝ)) | s ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_planarTripod_iff {p : ℝ × ℝ} : p ∈ planarTripod ↔
    (p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) := by
  rcases p with ⟨u, v⟩
  simp only [planarTripod, Set.mem_union, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ((⟨s, ⟨_, hs1⟩, rfl, rfl⟩ | ⟨s, ⟨hs0, hs1⟩, rfl, rfl⟩) | ⟨s, ⟨hs0, hs1⟩, rfl, rfl⟩)
    exacts [Or.inl ⟨⟨by linarith, hs1⟩, rfl⟩, Or.inr ⟨rfl, hs0, hs1⟩,
      Or.inl ⟨⟨by linarith, by linarith⟩, rfl⟩]
  · rintro (⟨⟨hu0, hu1⟩, rfl⟩ | ⟨rfl, hv0, hv1⟩)
    · by_cases hu : 0 ≤ u
      exacts [Or.inl (Or.inl ⟨u, ⟨hu, hu1⟩, rfl, rfl⟩),
        Or.inr ⟨-u, ⟨by linarith, by linarith⟩, by ring, rfl⟩]
    · exact Or.inl (Or.inr ⟨v, ⟨hv0, hv1⟩, rfl, rfl⟩)

/-- The planar tripod `planarTripod` is compact in `ℝ × ℝ`. -/
theorem isCompact_planarTripod : IsCompact planarTripod :=
  ((isCompact_Icc.image (continuous_id.prodMk continuous_const)).union
    (isCompact_Icc.image (continuous_const.prodMk continuous_id))).union
    (isCompact_Icc.image (continuous_neg.prodMk continuous_const))

/-- Compactness of `planarTripod` as a subtype of `ℝ × ℝ`. -/
instance instCompactSpacePlanarTripod : CompactSpace planarTripod :=
  isCompact_iff_compactSpace.mp isCompact_planarTripod

/-- Nonemptiness of `planarTripod` witnessed by `(0, 0)`. -/
instance instNonemptyPlanarTripod : Nonempty planarTripod := ⟨⟨(0, 0), by simp⟩⟩

/-- Nontriviality of `planarTripod` witnessed by `(0, 0)` and `(1, 0)`. -/
instance instNontrivialPlanarTripod : Nontrivial planarTripod :=
  ⟨⟨(0, 0), by simp⟩, ⟨(1, 0), by simp⟩, fun h ↦ by
    have h1 := congrArg (fun z : planarTripod ↦ z.val.1) h; norm_num at h1⟩

/-- The constant subspace `ℝ ∙ 1` is a `1`-dimensional Haar subspace on `planarTripod`. -/
theorem isHaarSubspace_const_planarTripod :
    IsHaarSubspace (ℝ ∙ (1 : C(planarTripod, ℝ))) 1 := by
  have h1_ne : (1 : C(planarTripod, ℝ)) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun f : C(planarTripod, ℝ) ↦ f ⟨(0, 0), by simp⟩) h0; norm_num at h
  have hli : LinearIndependent ℝ (fun _ : Fin 1 ↦ (1 : C(planarTripod, ℝ))) :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rw [Subsingleton.elim i 0]; simpa [h1_ne] using hg
  refine ⟨⟨((Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (by simp [Set.range_const]))
    ).equivFun⟩, fun v hv hv0 _ _ ↦ ⟨0, ?_⟩⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hc : c ≠ 0 := by rintro rfl; exact hv0 (zero_smul _ _)
  simp [hc]

private noncomputable def tripodPath0 (t : Set.Icc (0 : ℝ) 1) : planarTripod :=
  ⟨if t.val ≤ 1 / 3 then (1 - 15 / 4 * t.val, 0) else if t.val ≤ 5 / 6 then (-1 / 4, 0)
    else if t.val ≤ 11 / 12 then (-11 / 4 + 3 * t.val, 0) else (0, 12 * t.val - 11), by
    have := t.property.1; have := t.property.2; rw [mem_planarTripod_iff]; split_ifs
    exacts [Or.inl ⟨⟨by linarith, by linarith⟩, rfl⟩, Or.inl ⟨⟨by norm_num, by norm_num⟩, rfl⟩,
      Or.inl ⟨⟨by linarith, by linarith⟩, rfl⟩, Or.inr ⟨rfl, by linarith, by linarith⟩]⟩

private noncomputable def tripodPath1 (t : Set.Icc (0 : ℝ) 1) : planarTripod :=
  ⟨if t.val ≤ 1 / 3 then (0, 1) else if t.val ≤ 1 / 2 then (0, 3 - 6 * t.val)
    else if t.val ≤ 2 / 3 then (6 * t.val - 3, 0) else (1, 0), by
    have := t.property.1; have := t.property.2; rw [mem_planarTripod_iff]; split_ifs
    exacts [Or.inr ⟨rfl, by norm_num, by norm_num⟩, Or.inr ⟨rfl, by linarith, by linarith⟩,
      Or.inl ⟨⟨by linarith, by linarith⟩, rfl⟩, Or.inl ⟨⟨by norm_num, by norm_num⟩, rfl⟩]⟩

private lemma continuous_tripodPath0 : Continuous tripodPath0 := by
  refine Continuous.subtype_mk (Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_subtypeVal continuous_const fun _ _ ↦ by ext <;> linarith)
      continuous_subtypeVal continuous_const fun t _ ↦ by
        simp only [show t.val ≤ 11 / 12 by linarith, ↓reduceIte]; ext <;> linarith)
    continuous_subtypeVal continuous_const fun t _ ↦ by
      simp only [show t.val ≤ 5 / 6 by linarith, ↓reduceIte]; ext <;> linarith) _

private lemma continuous_tripodPath1 : Continuous tripodPath1 := by
  refine Continuous.subtype_mk (Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_subtypeVal continuous_const fun _ _ ↦ by ext <;> linarith)
      continuous_subtypeVal continuous_const fun t _ ↦ by
        simp only [show t.val ≤ 2 / 3 by linarith, ↓reduceIte]; ext <;> linarith)
    continuous_subtypeVal continuous_const fun t _ ↦ by
      simp only [show t.val ≤ 1 / 2 by linarith, ↓reduceIte]; ext <;> linarith) _

/-- **Mairhuber--Curtis planar tripod obstruction**: for every `n ≥ 2` and every subspace
`V : Submodule ℝ C(planarTripod, ℝ)`, `V` is not an `n`-dimensional Haar subspace on
`planarTripod`. -/
theorem not_isHaarSubspace_planarTripod {n : ℕ} (hn : 2 ≤ n)
    (V : Submodule ℝ C(planarTripod, ℝ)) : ¬ IsHaarSubspace V n := by
  intro hHaar
  let tailPt (j : Fin n) : planarTripod :=
    ⟨(-(1 / 2 + ((j : ℕ) + 1 : ℝ) / (2 * (n : ℝ) + 2)), 0), by
      rw [mem_planarTripod_iff]; refine Or.inl ⟨⟨?_, ?_⟩, rfl⟩
      · have hj_le : ((j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.is_lt
        have hfrac := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)
          zero_lt_two).mpr (by linarith : (((j : ℕ) + 1 : ℝ)) * 2 ≤ 1 * (2 * (n : ℝ) + 2))
        linarith
      · have : 0 ≤ ((j : ℕ) + 1 : ℝ) / (2 * (n : ℝ) + 2) := by positivity
        linarith⟩
  let xPath (s : ℝ) (j : Fin n) : planarTripod :=
    let t := Set.projIcc (0 : ℝ) 1 zero_le_one s
    if j.val = 0 then tripodPath0 t else if j.val = 1 then tripodPath1 t else tailPt j
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; norm_num [i0, i1] at this
  refine not_isHaarSubspace_of_continuous_det_neg hHaar xPath (fun j ↦ ?_) (fun s _ ↦ ?_)
    (Equiv.Perm.sign_swap hi01) ?_
  · dsimp [xPath]; split_ifs
    exacts [continuous_tripodPath0.comp continuous_projIcc,
      continuous_tripodPath1.comp continuous_projIcc, continuous_const]
  · set t := Set.projIcc (0 : ℝ) 1 zero_le_one s
    have h01_ne : tripodPath0 t ≠ tripodPath1 t := fun heq ↦ by
      have h1 := congrArg (fun z : planarTripod ↦ z.val.1) heq
      have h2 := congrArg (fun z : planarTripod ↦ z.val.2) heq
      dsimp [tripodPath0, tripodPath1] at h1 h2; split_ifs at h1 h2 <;> linarith
    have hhead (j : Fin n) (hj : j.val = 0 ∨ j.val = 1) : -1 / 2 < (xPath s j).val.1 := by
      have := t.property.1; have := t.property.2; rcases hj with hj0 | hj1
      · simp only [xPath, hj0, ↓reduceIte, tripodPath0]; split_ifs <;> linarith
      · rw [show xPath s j = tripodPath1 t by simp [xPath, hj1]; rfl]
        dsimp [tripodPath1]; split_ifs <;> linarith
    have htail (j : Fin n) (hj0 : j.val ≠ 0) (hj1 : j.val ≠ 1) : (xPath s j).val.1 < -1 / 2 := by
      simp only [xPath, hj0, hj1, ↓reduceIte, tailPt]
      have : 0 < ((j : ℕ) + 1 : ℝ) / (2 * (n : ℝ) + 2) := by positivity
      linarith
    have hmix {a b : Fin n} (ha : a.val = 0 ∨ a.val = 1) (hb : ¬ (b.val = 0 ∨ b.val = 1))
        (hab : xPath s a = xPath s b) : False := by
      push Not at hb
      linarith [hhead a ha, htail b hb.1 hb.2, congrArg (fun z : planarTripod ↦ z.val.1) hab]
    intro j₁ j₂ hjj
    by_cases h₁ : j₁.val = 0 ∨ j₁.val = 1 <;> by_cases h₂ : j₂.val = 0 ∨ j₂.val = 1
    · rcases h₁ with hj₁0 | hj₁1 <;> rcases h₂ with hj₂0 | hj₂1
      · exact Fin.ext (hj₁0.trans hj₂0.symm)
      · simp only [xPath, hj₁0, hj₂1, ↓reduceIte] at hjj; norm_num at hjj; exact (h01_ne hjj).elim
      · simp only [xPath, hj₁1, hj₂0, ↓reduceIte] at hjj; norm_num at hjj
        exact (h01_ne hjj.symm).elim
      · exact Fin.ext (hj₁1.trans hj₂1.symm)
    · exact (hmix h₁ h₂ hjj).elim
    · exact (hmix h₂ h₁ hjj.symm).elim
    · push Not at h₁ h₂
      simp only [xPath, h₁.1, h₁.2, h₂.1, h₂.2, ↓reduceIte, tailPt] at hjj
      have h := congrArg (fun z : planarTripod ↦ z.val.1) hjj
      have hpos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
      have hmul := (div_eq_div_iff hpos.ne' hpos.ne').mp (by linarith :
        ((j₁ : ℕ) + 1 : ℝ) / (2 * (n : ℝ) + 2) = ((j₂ : ℕ) + 1 : ℝ) / (2 * (n : ℝ) + 2))
      exact Fin.ext (Nat.cast_injective (by nlinarith : ((j₁ : ℕ) : ℝ) = (j₂ : ℕ)))
  · funext j; apply Subtype.ext
    by_cases hj0 : j = i0
    · subst hj0; rw [Function.comp_apply, Equiv.swap_apply_left]
      norm_num [xPath, Set.projIcc, tripodPath0, tripodPath1, i0, i1]
    · by_cases hj1 : j = i1
      · subst hj1; rw [Function.comp_apply, Equiv.swap_apply_right]
        norm_num [xPath, Set.projIcc, tripodPath0, tripodPath1, i0, i1]
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
        simp [xPath, show j.val ≠ 0 from fun h ↦ hj0 (Fin.ext h),
          show j.val ≠ 1 from fun h ↦ hj1 (Fin.ext h)]

/-- No subspace `V : Submodule ℝ C(planarTripod, ℝ)` with basis indexed by `Fin n` (`n ≥ 2`) is
Chebyshev in `C(planarTripod, ℝ)`. -/
theorem not_isChebyshev_planarTripod_of_basis {n : ℕ} (hn : 2 ≤ n)
    {V : Submodule ℝ C(planarTripod, ℝ)} (b : Module.Basis (Fin n) ℝ V) :
    ¬ NormedSpace.IsChebyshev (V : Set C(planarTripod, ℝ)) := by
  rw [isChebyshev_iff_isHaarSubspace b]; exact not_isHaarSubspace_planarTripod hn V

/-- No finite-dimensional subspace `V : Submodule ℝ C(planarTripod, ℝ)` of dimension
`2 ≤ Module.finrank ℝ V` is Chebyshev in `C(planarTripod, ℝ)`. -/
theorem not_isChebyshev_planarTripod {V : Submodule ℝ C(planarTripod, ℝ)}
    [FiniteDimensional ℝ V] (hdim : 2 ≤ Module.finrank ℝ V) :
    ¬ NormedSpace.IsChebyshev (V : Set C(planarTripod, ℝ)) := by
  rw [isChebyshev_iff_exists_isHaarSubspace]
  rintro ⟨n, hn⟩; exact not_isHaarSubspace_planarTripod (hn.finrank_eq ▸ hdim) V hn
end PlanarTripod
end ContinuousMap

namespace AddCircle
section CircleObstruction

/-- **Even-dimensional Haar obstruction on `AddCircle T`**: for `T > 0` and `m ≥ 1`, no subspace
`V : Submodule ℝ C(AddCircle T, ℝ)` is a `(2 * m)`-dimensional Haar subspace on `AddCircle T`. -/
theorem not_isHaarSubspace_even {T : ℝ} [hT : Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (V : Submodule ℝ C(AddCircle T, ℝ)) : ¬ ContinuousMap.IsHaarSubspace V (2 * m) := by
  intro hHaar0; obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, 2 * m = d + 1 := ⟨2 * m - 1, by omega⟩
  have hHaar : ContinuousMap.IsHaarSubspace V (d + 1) := hd_eq ▸ hHaar0
  have hd_odd : Odd d := ⟨m - 1, by omega⟩
  have hn_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  let xRot (s : ℝ) (j : Fin (d + 1)) : AddCircle T := (((j : ℕ) + s) * T / ((d + 1 : ℕ) : ℝ) : ℝ)
  have hsign : Equiv.Perm.sign (finRotate (d + 1)) = -1 := by
    rw [sign_finRotate (d + 1), Nat.add_sub_cancel]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      hd_odd.neg_one_pow])
  refine ContinuousMap.not_isHaarSubspace_of_continuous_det_neg hHaar xRot
    (fun j ↦ (AddCircle.continuous_mk' T).comp (by fun_prop))
    (fun s hs j₁ j₂ hjj ↦ ?_) hsign ?_
  · have hreal : ((j₁ : ℕ) + s) * T / ((d + 1 : ℕ) : ℝ) =
        ((j₂ : ℕ) + s) * T / ((d + 1 : ℕ) : ℝ) := by
      by_cases hs1 : s < 1
      · have hmem (j : Fin (d + 1)) :
            ((j : ℕ) + s) * T / ((d + 1 : ℕ) : ℝ) ∈ Set.Ico (0 : ℝ) (0 + T) := by
          rw [zero_add]; refine ⟨by have := hs.1; have := hT.out; positivity, ?_⟩
          have hj : ((j : ℕ) : ℝ) + 1 ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast j.is_lt
          exact (div_lt_iff₀ hn_pos).mpr (by nlinarith [hT.out])
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem j₁) (hmem j₂)).mp hjj
      · have hs_eq : s = 1 := le_antisymm hs.2 (not_lt.mp hs1); subst hs_eq
        have hmem (j : Fin (d + 1)) :
            ((j : ℕ) + (1 : ℝ)) * T / ((d + 1 : ℕ) : ℝ) ∈ Set.Ioc (0 : ℝ) (0 + T) := by
          rw [zero_add]; refine ⟨by have := hT.out; positivity, ?_⟩
          have hj : ((j : ℕ) : ℝ) + 1 ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast j.is_lt
          exact (div_le_iff₀ hn_pos).mpr (by nlinarith [hT.out])
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hmem j₁) (hmem j₂)).mp hjj
    exact Fin.ext <| Nat.cast_injective <| add_right_cancel <|
      mul_right_cancel₀ hT.out.ne' ((div_left_inj₀ hn_pos.ne').mp hreal)
  · funext j; rw [Function.comp_apply]; dsimp [xRot]; rw [coe_finRotate]; split_ifs with hlast
    · subst hlast; rw [Fin.val_last]
      have hcalc : ((d : ℝ) + 1) * T / ((d + 1 : ℕ) : ℝ) = (0 : ℝ) + T := by
        have hd_ne : (d : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hd_ne]; ring
      rw [hcalc, AddCircle.coe_add_period]; simp
    · push_cast; ring_nf

/-- No subspace `V : Submodule ℝ C(AddCircle T, ℝ)` with basis indexed by `Fin (2 * m)` (`m ≥ 1`)
is Chebyshev in `C(AddCircle T, ℝ)`. -/
theorem not_isChebyshev_even_of_basis {T : ℝ} [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    {V : Submodule ℝ C(AddCircle T, ℝ)} (b : Module.Basis (Fin (2 * m)) ℝ V) :
    ¬ NormedSpace.IsChebyshev (V : Set C(AddCircle T, ℝ)) := by
  rw [ContinuousMap.isChebyshev_iff_isHaarSubspace b]; exact not_isHaarSubspace_even hm V

/-- No finite-dimensional subspace `V : Submodule ℝ C(AddCircle T, ℝ)` of positive even dimension
`Module.finrank ℝ V = 2 * m` (`m ≥ 1`) is Chebyshev in `C(AddCircle T, ℝ)`. -/
theorem not_isChebyshev_even {T : ℝ} [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    {V : Submodule ℝ C(AddCircle T, ℝ)} [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2 * m) :
    ¬ NormedSpace.IsChebyshev (V : Set C(AddCircle T, ℝ)) := by
  rw [ContinuousMap.isChebyshev_iff_exists_isHaarSubspace]
  rintro ⟨n, hn⟩; exact not_isHaarSubspace_even hm V ((hn.finrank_eq.symm.trans hdim) ▸ hn)

/-- The `k`-th real cosine Fourier mode `x ↦ (fourier k x).re` on `AddCircle T`. -/
noncomputable def realFourierCos (T : ℝ) (k : ℕ) : C(AddCircle T, ℝ) :=
  ⟨fun x ↦ (@fourier T (k : ℤ) x).re, Complex.continuous_re.comp (@fourier T (k : ℤ)).continuous⟩

/-- Definitional equation for `AddCircle.realFourierCos`. -/
theorem realFourierCos_def (T : ℝ) (k : ℕ) :
    ⇑(realFourierCos T k) = fun x : AddCircle T ↦ (@fourier T (k : ℤ) x).re := rfl

@[simp, grind =] theorem realFourierCos_apply (T : ℝ) (k : ℕ) (x : AddCircle T) :
    realFourierCos T k x = (@fourier T (k : ℤ) x).re := rfl

/-- The `k`-th real sine Fourier mode `x ↦ (fourier k x).im` on `AddCircle T`. -/
noncomputable def realFourierSin (T : ℝ) (k : ℕ) : C(AddCircle T, ℝ) :=
  ⟨fun x ↦ (@fourier T (k : ℤ) x).im, Complex.continuous_im.comp (@fourier T (k : ℤ)).continuous⟩

/-- Definitional equation for `AddCircle.realFourierSin`. -/
theorem realFourierSin_def (T : ℝ) (k : ℕ) :
    ⇑(realFourierSin T k) = fun x : AddCircle T ↦ (@fourier T (k : ℤ) x).im := rfl

@[simp, grind =] theorem realFourierSin_apply (T : ℝ) (k : ℕ) (x : AddCircle T) :
    realFourierSin T k x = (@fourier T (k : ℤ) x).im := rfl

/-- The **real trigonometric polynomial subspace** `𝒯_N(𝕋_T, ℝ) ⊆ C(AddCircle T, ℝ)` of degree at
most `N`, spanned over `ℝ` by `realFourierCos T k` and `realFourierSin T k` for `0 ≤ k ≤ N`. -/
noncomputable def realTrigPolySubspace (T : ℝ) (N : ℕ) : Submodule ℝ C(AddCircle T, ℝ) :=
  Submodule.span ℝ ((realFourierCos T '' Set.Iic N) ∪ (realFourierSin T '' Set.Iic N))

/-- Definitional equation for `AddCircle.realTrigPolySubspace`. -/
theorem realTrigPolySubspace_def (T : ℝ) (N : ℕ) : realTrigPolySubspace T N =
    Submodule.span ℝ ((realFourierCos T '' Set.Iic N) ∪ (realFourierSin T '' Set.Iic N)) := rfl

private noncomputable def realTrigBasisFun (T : ℝ) (N : ℕ) (i : Fin (2 * N + 1)) :
    C(AddCircle T, ℝ) :=
  if i.val ≤ N then realFourierCos T i.val else realFourierSin T (i.val - N)

private lemma range_realTrigBasisFun_span_eq (T : ℝ) (N : ℕ) :
    Submodule.span ℝ (Set.range (realTrigBasisFun T N)) = realTrigPolySubspace T N := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; dsimp [realTrigBasisFun]; split_ifs with hi
    · exact Submodule.subset_span (Or.inl ⟨i.val, hi, rfl⟩)
    · have := i.isLt; exact Submodule.subset_span (Or.inr ⟨i.val - N, show i.val - N ≤
        N by omega, rfl⟩)
  · rintro _ (⟨k, hkN, rfl⟩ | ⟨k, hkN, rfl⟩)
    · exact Submodule.subset_span ⟨⟨k, by have : k ≤ N := hkN; omega⟩,
        by simp [realTrigBasisFun, show k ≤ N from hkN]⟩
    · have hkN' : k ≤ N := hkN; rcases eq_or_ne k 0 with rfl | hk0
      · rw [show realFourierSin T 0 = 0 by ext x; simp [realFourierSin_apply]]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨k + N, by omega⟩,
          by simp [realTrigBasisFun, show ¬ (k + N ≤ N) by omega]⟩

private noncomputable def trigModePoly (N : ℕ) (j : Fin (2 * N + 1)) : ℂ[X] :=
  if j.val ≤ N then
    (2⁻¹ : ℂ) • ((Polynomial.X : ℂ[X]) ^ (N + j.val) + (Polynomial.X : ℂ[X]) ^ (N - j.val))
  else (-Complex.I / 2 : ℂ) •
    ((Polynomial.X : ℂ[X]) ^ (N + (j.val - N)) - (Polynomial.X : ℂ[X]) ^ (N - (j.val - N)))

private noncomputable def trigLaurentPoly (N : ℕ) (g : Fin (2 * N + 1) → ℝ) : ℂ[X] :=
  ∑ j : Fin (2 * N + 1), (g j : ℂ) • trigModePoly N j

private lemma trigLaurentPoly_degree_le (N : ℕ) (g : Fin (2 * N + 1) → ℝ) :
    (trigLaurentPoly N g).degree ≤ (2 * N : ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  have := j.isLt; refine (Polynomial.degree_smul_le _ _).trans ?_
  have hpow {a : ℕ} (ha : a ≤ 2 * N) : ((Polynomial.X : ℂ[X]) ^ a).degree ≤ (2 * N : ℕ) :=
    (Polynomial.degree_X_pow_le _).trans (Nat.cast_le.mpr ha)
  dsimp [trigModePoly]; split_ifs with hj
  · exact (Polynomial.degree_smul_le _ _).trans <| (Polynomial.degree_add_le _ _).trans <|
      max_le (hpow (by omega)) (hpow (by omega))
  · exact (Polynomial.degree_smul_le _ _).trans <| (Polynomial.degree_sub_le _ _).trans <|
      max_le (hpow (by omega)) (hpow (by omega))

private lemma trigLaurentPoly_eval (T : ℝ) (N : ℕ) (g : Fin (2 * N + 1) → ℝ) (x : AddCircle T) :
    (trigLaurentPoly N g).eval (AddCircle.toCircle x : ℂ) = ((AddCircle.toCircle x : ℂ)) ^ N *
      (((∑ j : Fin (2 * N + 1), g j • realTrigBasisFun T N j) x : ℝ) : ℂ) := by
  set z : ℂ := (AddCircle.toCircle x : ℂ); have hz_ne : z ≠ 0 := Circle.coe_ne_zero _
  have hpow (k : ℕ) : @fourier T (k : ℤ) x = z ^ k ∧ @fourier T (-(k : ℤ)) x = z⁻¹ ^ k := by
    have hp : @fourier T (k : ℤ) x = z ^ k := by
      rw [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
    exact ⟨hp, by rw [fourier_neg, hp, map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv]⟩
  have hcancel {k : ℕ} (hk : k ≤ N) : z ^ N * z⁻¹ ^ k = z ^ (N - k) := by
    rw [show z ^ N = z ^ (N - k) * z ^ k by rw [← pow_add, Nat.sub_add_cancel hk], inv_pow,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hz_ne), mul_one]
  change (Polynomial.evalRingHom z) (trigLaurentPoly N g) = _; rw [trigLaurentPoly, map_sum]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((g j : ℂ) • trigModePoly N j).eval z =
    z ^ N * ((g j : ℂ) * (realTrigBasisFun T N j x : ℂ))
  rw [Polynomial.eval_smul, smul_eq_mul, ← mul_assoc (z ^ N), mul_comm (z ^ N) (g j : ℂ), mul_assoc]
  congr 1; dsimp [trigModePoly, realTrigBasisFun]; split_ifs with hj
  · simp only [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      smul_eq_mul, realFourierCos_apply]
    rw [show ((@fourier T (j.val : ℤ) x).re : ℂ) =
        (2⁻¹ : ℂ) * (@fourier T (j.val : ℤ) x + @fourier T (-(j.val : ℤ)) x) by
      rw [fourier_neg, Complex.add_conj]; push_cast; ring,
      (hpow j.val).1, (hpow j.val).2, pow_add, ← hcancel hj]; ring
  · set k : ℕ := j.val - N; have hkN : k ≤ N := by have := j.isLt; omega
    simp only [Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      smul_eq_mul, realFourierSin_apply]
    have him : ((@fourier T (k : ℤ) x).im : ℂ) =
        (-Complex.I / 2 : ℂ) * (@fourier T (k : ℤ) x - @fourier T (-(k : ℤ)) x) := by
      rw [fourier_neg, Complex.sub_conj]; push_cast
      linear_combination ((@fourier T (k : ℤ) x).im : ℂ) * Complex.I_sq
    rw [him, (hpow k).1, (hpow k).2, pow_add, ← hcancel hkN]; ring

private lemma trigLaurentPoly_eq_zero_iff (N : ℕ) (g : Fin (2 * N + 1) → ℝ) :
    trigLaurentPoly N g = 0 ↔ g = 0 := by
  refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun hg ↦ by simp [trigLaurentPoly, hg]⟩; change g i = 0
  have hcoeff (m : ℕ) : ∑ j : Fin (2 * N + 1), (g j : ℂ) * (trigModePoly N j).coeff m = 0 := by
    have hm := congrArg (Polynomial.lcoeff ℂ m) h0
    rw [trigLaurentPoly, map_sum, map_zero] at hm; simpa [Polynomial.lcoeff_apply] using hm
  have hoff {k : ℕ} {j : Fin (2 * N + 1)} (hcos : j.val ≠ k) (hsin : k = 0 ∨ j.val ≠ k + N) :
      (trigModePoly N j).coeff (N + k) = 0 := by
    have := j.isLt; dsimp [trigModePoly]; split_ifs
    · simp [Polynomial.coeff_X_pow, hcos.symm, show N + k ≠ N - j.val by omega]
    · simp [Polynomial.coeff_X_pow,
        show k ≠ j.val - N by omega, show N + k ≠ N - (j.val - N) by omega]
  by_cases hi0 : i.val = 0
  · have hc := hcoeff N; rw [Finset.sum_eq_single ⟨0, by omega⟩] at hc
    · simp only [trigModePoly, zero_le, ↓reduceIte, add_zero, tsub_zero,
      AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_add, Polynomial.coeff_X_pow, smul_eq_mul] at hc
      rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
      exact Complex.ofReal_eq_zero.mp (by linear_combination hc)
    · intro j _ hj_ne; simpa using mul_eq_zero_of_right (g j : ℂ)
        (hoff (k := 0) (fun h ↦ hj_ne (Fin.ext h)) (Or.inl rfl))
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  · have := i.isLt; set k : ℕ := if i.val ≤ N then i.val else i.val - N
    have hk1 : 1 ≤ k := by dsimp [k]; split_ifs <;> omega
    have hkN : k ≤ N := by dsimp [k]; split_ifs <;> omega
    let jCos : Fin (2 * N + 1) := ⟨k, by omega⟩; let jSin : Fin (2 * N + 1) := ⟨k + N, by omega⟩
    have hne_pair : jCos ≠ jSin := fun h ↦ by
      have := congrArg Fin.val h; dsimp [jCos, jSin] at this; omega
    have hpos := hcoeff (N + k)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jCos),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ jSin⟩),
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hoff (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h))
          (Or.inr fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)), mul_zero], add_zero] at hpos
    have h2 : N + k ≠ N - k := by omega
    have hcos_c : (trigModePoly N jCos).coeff (N + k) = 2⁻¹ := by
      simp [trigModePoly, jCos, hkN, Polynomial.coeff_X_pow, h2]
    have hsin_c : (trigModePoly N jSin).coeff (N + k) = -Complex.I / 2 := by
      simp [trigModePoly, jSin, show ¬ (k + N ≤ N) by omega, Polynomial.coeff_X_pow, h2]
    rw [hcos_c, hsin_c] at hpos
    have hrect : (((g jCos / 2 : ℝ) : ℂ) + (((-g jSin / 2 : ℝ) : ℂ) * Complex.I)) = 0 := by
      push_cast; linear_combination hpos
    by_cases hiN : i.val ≤ N
    · have hre := congrArg Complex.re hrect
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
      rw [show i = jCos from Fin.ext (by simp [jCos, k, hiN])]; linarith
    · have him := congrArg Complex.im hrect
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him
      rw [show i = jSin from Fin.ext (by simp only [jSin, k, hiN, ↓reduceIte]; omega)]; linarith

/-- **Real trigonometric polynomial Haar theorem**: for `T > 0` and `N : ℕ`, the real trigonometric
polynomial subspace `realTrigPolySubspace T N` is a `(2 * N + 1)`-dimensional Haar subspace on
`AddCircle T`. -/
theorem isHaarSubspace_realTrigPolySubspace {T : ℝ} [hT : Fact (0 < T)] (N : ℕ) :
    ContinuousMap.IsHaarSubspace (realTrigPolySubspace T N) (2 * N + 1) := by
  have hinj_z : Injective (fun y : AddCircle T ↦ (AddCircle.toCircle y : ℂ)) :=
    fun y₁ y₂ h ↦ AddCircle.injective_toCircle hT.out.ne' (Subtype.ext h)
  have hli : LinearIndependent ℝ (realTrigBasisFun T N) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hp0 : trigLaurentPoly N g = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have : Infinite (AddCircle T) := by
        refine Infinite.of_injective (fun m : ℕ ↦ ((T / ((m : ℝ) + 2) : ℝ) : AddCircle T))
          fun m₁ m₂ hm ↦ ?_
        have hmem (m : ℕ) : T / ((m : ℝ) + 2) ∈ Set.Ico (0 : ℝ) (0 + T) := by
          rw [zero_add]; exact ⟨by have := hT.out; positivity,
            (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hT.out])⟩
        have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem m₁) (hmem m₂)).mp hm
        have hmul := (div_eq_div_iff (by positivity : ((m₁ : ℝ) + 2) ≠ 0)
          (by positivity : ((m₂ : ℝ) + 2) ≠ 0)).mp hreal
        exact Nat.cast_injective (by nlinarith [hT.out] : (m₁ : ℝ) = (m₂ : ℝ))
      refine (Set.infinite_range_of_injective hinj_z).mono ?_; rintro _ ⟨x, rfl⟩
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, trigLaurentPoly_eval, hg,
        zero_apply, Complex.ofReal_zero, mul_zero]
    exact congrFun ((trigLaurentPoly_eq_zero_iff N g).mp hp0) i
  let b : Module.Basis (Fin (2 * N + 1)) ℝ (realTrigPolySubspace T N) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (range_realTrigBasisFun_span_eq T N))
  refine ⟨⟨b.equivFun⟩, fun v hv hv0 x hx ↦ ?_⟩
  let g : Fin (2 * N + 1) → ℝ := b.equivFun ⟨v, hv⟩
  have hv_sum : v = ∑ j : Fin (2 * N + 1), g j • realTrigBasisFun T N j := by
    have hval := congrArg Subtype.val (b.sum_equivFun ⟨v, hv⟩); rw [Submodule.coe_sum] at hval
    refine hval.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    change (g j • b j : realTrigPolySubspace T N).val = g j • realTrigBasisFun T N j
    rw [SetLike.val_smul]; simp [b, Module.Basis.span_apply]
  have hg_ne : g ≠ 0 := fun hg0 ↦ hv0 (by rw [hv_sum, hg0]; simp)
  by_contra hall; push Not at hall
  exact ContinuousMap.not_forall_eval_eq_zero_of_degree_le
    (mt (trigLaurentPoly_eq_zero_iff N g).mp hg_ne) (trigLaurentPoly_degree_le N g) hinj_z hx
    fun j ↦ by rw [trigLaurentPoly_eval, ← hv_sum, hall j, Complex.ofReal_zero, mul_zero]

/-- **Chebyshev uniqueness of best uniform real trigonometric approximation**: for `T > 0` and
`N : ℕ`, `realTrigPolySubspace T N` is a Chebyshev set in `C(AddCircle T, ℝ)`. -/
theorem isChebyshev_realTrigPolySubspace {T : ℝ} [Fact (0 < T)] (N : ℕ) :
    NormedSpace.IsChebyshev (realTrigPolySubspace T N : Set C(AddCircle T, ℝ)) := by
  have hHaar := isHaarSubspace_realTrigPolySubspace (T := T) N
  have := hHaar.finiteDimensional
  exact (ContinuousMap.isChebyshev_iff_exists_isHaarSubspace _).mpr ⟨2 * N + 1, hHaar⟩
end CircleObstruction
end AddCircle
