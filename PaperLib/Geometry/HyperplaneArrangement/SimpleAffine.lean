module

public import PaperLib.Geometry.HyperplaneArrangement.Face

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Simple Affine Hyperplane Arrangements and Edelsbrunner–Zaslavsky Face Enumeration

Theory of simple (general-position) real affine hyperplane arrangements
`A : ι → (V →ₗ[ℝ] ℝ) × ℝ` on a finite-dimensional real vector space `V` and the exact enumeration
of their `p`-dimensional faces (cells) for every `0 ≤ p ≤ finrank ℝ V` (Zaslavsky 1975;
Edelsbrunner 1987, Theorem 1.3).

## Main declarations

- `HyperplaneArrangement.IsSimpleAffine`, `HyperplaneArrangement.isSimpleAffine_def`,
  `HyperplaneArrangement.isSimpleAffine_iff`: general-position predicate requiring linear
  independence of linear parts on subsets of cardinality `≤ finrank ℝ V` and empty common
  intersection on subsets of cardinality `> finrank ℝ V`.
- `HyperplaneArrangement.IsSimpleAffine.comp_injective`,
  `HyperplaneArrangement.isSimpleAffine_comp_equiv`, `HyperplaneArrangement.mapAffineFamily`,
  `HyperplaneArrangement.IsSimpleAffine.mapAffineFamily`,
  `HyperplaneArrangement.isSimpleAffine_mapAffineFamily_iff`: invariance under injective reindexing,
  index equivalences, and ambient linear equivalences.
- `HyperplaneArrangement.exists_eval_eq_zero_of_isSimpleAffine`,
  `HyperplaneArrangement.finrank_iInf_ker_of_isSimpleAffine`,
  `HyperplaneArrangement.existsUnique_eval_eq_zero_of_isSimpleAffine`,
  `HyperplaneArrangement.isSimpleAffine_iff_unique_inter_of_le`: nonemptiness and codimension of
  intersection flats, and the characterization via unique `d`-fold intersections and empty
  `(d + 1)`-fold intersections when `finrank ℝ V ≤ Fintype.card ι`.
- `HyperplaneArrangement.zeroSet`, `HyperplaneArrangement.vectorSpan_face_eq_iInf_ker`,
  `HyperplaneArrangement.faceDim_eq_finrank_sub_card_zeroSet`,
  `HyperplaneArrangement.restrictToFlat`, `HyperplaneArrangement.IsSimpleAffine.restrictToFlat`,
  `HyperplaneArrangement.faceZeroSetEquiv`, `HyperplaneArrangement.faceOfDimZeroSetEquiv`:
  vanishing-hyperplane sets of faces, direction-subspace identification, codimension formula, and
  bijection onto top-dimensional chambers of restricted simple arrangements on intersection flats.
- `HyperplaneArrangement.card_faceOfDim_top_of_isSimpleAffine`,
  `HyperplaneArrangement.card_faceOfDim_eq_choose_mul_sum_of_isSimpleAffine`,
  `HyperplaneArrangement.card_faceOfDim_of_isSimpleAffine`,
  `HyperplaneArrangement.card_face_of_isSimpleAffine`: exact enumeration of top-dimensional
  chambers, `p`-dimensional cells (`∑_{i = 0}^p (d - i).choose (p - i) * n.choose (d - i)`), and
  total faces (`∑_{k = 0}^d 2^k * n.choose k`).
- `HyperplaneArrangement.triangleLinesAffine`, `HyperplaneArrangement.parallelLinesAffine`:
  concrete 3-line simple witness in `ℝ²` (`3` vertices, `9` edges, `7` chambers) and 2-parallel-line
  non-simple sharpness witness (`3 ≠ 4` chambers).

## References

* Herbert Edelsbrunner, Alexey Garber, Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, et
  al., *Brillouin Zones of Integer Lattices and Their Perturbations*, arXiv:2204.01077 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace HyperplaneArrangement

/-! ### Simple affine arrangements and flat intersection geometry -/

section SimpleAffine

variable {ι ι' V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private lemma linearIndependent_iff_surjective_pi {α : Type*} [Finite α]
    (φ : α → (V →ₗ[ℝ] ℝ)) :
    LinearIndependent ℝ φ ↔ Function.Surjective (LinearMap.pi φ) := by
  classical
  let _ := Fintype.ofFinite α
  constructor
  · intro hli
    by_contra hns
    have hlt : LinearMap.range (LinearMap.pi φ) < ⊤ :=
      lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hns)
    obtain ⟨g, hg_ne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    have hcomb : ∑ a : α, g (Pi.single a 1) • φ a = 0 := by
      ext x
      have hgx : g (LinearMap.pi φ x) = 0 := hker ⟨x, rfl⟩
      have hdecomp : LinearMap.pi φ x = ∑ a : α, (φ a x) • Pi.single a (1 : ℝ) := by
        ext b; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hgx
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      have hterm : ∑ a : α, (g (Pi.single a 1) • φ a) x =
          ∑ a : α, g ((φ a x) • Pi.single a (1 : ℝ)) :=
        Finset.sum_congr rfl fun a _ ↦ by
          simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm]
      rw [hterm]
      exact hgx
    have hg0 : ∀ a : α, g (Pi.single a 1) = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun a ↦ g (Pi.single a 1)) hcomb
    refine hg_ne (LinearMap.ext fun w ↦ ?_)
    have hw : w = ∑ a : α, w a • Pi.single a (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]
    simp [hg0]
  · intro hsurj
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    let ea : α → ℝ := Pi.single a 1
    obtain ⟨v, hv⟩ := hsurj ea
    have hval := DFunLike.congr_fun hc v
    rw [LinearMap.sum_apply, LinearMap.zero_apply] at hval
    have hv' : ∀ b : α, φ b v = ea b := fun b ↦ congrFun hv b
    have hsum : ∑ b : α, (c b • φ b) v = c a := by
      calc ∑ b : α, (c b • φ b) v
        _ = ∑ b : α, c b * ea b :=
            Finset.sum_congr rfl fun b _ ↦ by simp [hv' b]
        _ = c a := by simp [ea, Pi.single_apply]
    exact hsum ▸ hval

/-- A real affine hyperplane arrangement `A : ι → (V →ₗ[ℝ] ℝ) × ℝ` on a real vector space `V`
is *simple* (in general position) if `V` is finite-dimensional, every subset `S` of at most
`finrank ℝ V` hyperplanes has linearly independent linear parts, and every subset `S` of strictly
more than `finrank ℝ V` hyperplanes has empty common intersection. -/
def IsSimpleAffine (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : Prop :=
  FiniteDimensional ℝ V ∧
  (∀ S : Finset ι, S.card ≤ Module.finrank ℝ V →
    LinearIndependent ℝ (fun i : S ↦ (A i.val).1)) ∧
  (∀ S : Finset ι, Module.finrank ℝ V < S.card →
    (⋂ i ∈ S, {x : V | eval (A i) x = 0}) = ∅)

theorem isSimpleAffine_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    IsSimpleAffine A ↔
      FiniteDimensional ℝ V ∧
      (∀ S : Finset ι, S.card ≤ Module.finrank ℝ V →
        LinearIndependent ℝ (fun i : S ↦ (A i.val).1)) ∧
      (∀ S : Finset ι, Module.finrank ℝ V < S.card →
        (⋂ i ∈ S, {x : V | eval (A i) x = 0}) = ∅) := Iff.rfl

@[grind =]
theorem isSimpleAffine_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    IsSimpleAffine A ↔
      FiniteDimensional ℝ V ∧
      (∀ S : Finset ι, S.card ≤ Module.finrank ℝ V →
        LinearIndependent ℝ (fun i : S ↦ (A i.val).1)) ∧
      (∀ S : Finset ι, Module.finrank ℝ V < S.card →
        (⋂ i ∈ S, {x : V | eval (A i) x = 0}) = ∅) := Iff.rfl

theorem IsSimpleAffine.finiteDimensional
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) : FiniteDimensional ℝ V :=
  hA.1

theorem IsSimpleAffine.linearIndependent
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {S : Finset ι}
    (hS : S.card ≤ Module.finrank ℝ V) :
    LinearIndependent ℝ (fun i : S ↦ (A i.val).1) :=
  hA.2.1 S hS

theorem IsSimpleAffine.iInter_eq_empty
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {S : Finset ι}
    (hS : Module.finrank ℝ V < S.card) :
    (⋂ i ∈ S, {x : V | eval (A i) x = 0}) = ∅ :=
  hA.2.2 S hS

/-- Pulling back a simple affine arrangement along an injective reindexing map preserves
`IsSimpleAffine`. -/
theorem IsSimpleAffine.comp_injective
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {f : ι' → ι}
    (hf : Function.Injective f) :
    IsSimpleAffine (A ∘ f) := by
  refine ⟨hA.1, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · let T : Finset ι := S.map ⟨f, hf⟩
    have hT : T.card ≤ Module.finrank ℝ V := by simpa [T] using hS
    have hli := hA.2.1 T hT
    let g : S → T := fun i ↦ ⟨f i.val, Finset.mem_map_of_mem ⟨f, hf⟩ i.property⟩
    have hg : Function.Injective g := fun i₁ i₂ h ↦
      Subtype.ext (hf (congrArg Subtype.val h))
    exact hli.comp g hg
  · let T : Finset ι := S.map ⟨f, hf⟩
    have hT : Module.finrank ℝ V < T.card := by simpa [T] using hS
    have hemp := hA.2.2 T hT
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxT : x ∈ ⋂ j ∈ T, {x : V | eval (A j) x = 0} := by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Function.comp_apply] at hx ⊢
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact hx i hi
    rw [hemp] at hxT
    exact hxT

/-- Reindexing an affine arrangement along an equivalence preserves `IsSimpleAffine`. -/
@[simp]
theorem isSimpleAffine_comp_equiv
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (e : ι' ≃ ι) :
    IsSimpleAffine (A ∘ e) ↔ IsSimpleAffine A :=
  ⟨fun h ↦ by
    have h' := h.comp_injective e.symm.injective
    simpa [Function.comp_def] using h',
   fun h ↦ h.comp_injective e.injective⟩

/-- Pushforward of an indexed affine hyperplane family `A` along a linear equivalence
`e : V ≃ₗ[ℝ] W`. -/
def mapAffineFamily (e : V ≃ₗ[ℝ] W) (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : ι → (W →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ ((A i).1.comp e.symm.toLinearMap, (A i).2)

lemma mapAffineFamily_def (e : V ≃ₗ[ℝ] W) (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    mapAffineFamily e A = fun i ↦ ((A i).1.comp e.symm.toLinearMap, (A i).2) := rfl

@[simp, grind =]
lemma eval_mapAffineFamily (e : V ≃ₗ[ℝ] W) (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (i : ι) (y : W) :
    eval (mapAffineFamily e A i) y = eval (A i) (e.symm y) := rfl

@[simp]
lemma mapAffineFamily_refl (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    mapAffineFamily (LinearEquiv.refl ℝ V) A = A := by
  funext i; ext <;> rfl

lemma mapAffineFamily_trans {U : Type*} [AddCommGroup U] [Module ℝ U]
    (e₁ : V ≃ₗ[ℝ] W) (e₂ : W ≃ₗ[ℝ] U) (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    mapAffineFamily e₂ (mapAffineFamily e₁ A) = mapAffineFamily (e₁.trans e₂) A := by
  funext i; ext <;> rfl

/-- Transporting a simple affine arrangement along a linear equivalence preserves
`IsSimpleAffine`. -/
theorem IsSimpleAffine.mapAffineFamily
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) (e : V ≃ₗ[ℝ] W) :
    IsSimpleAffine (mapAffineFamily e A) := by
  have hdim : Module.finrank ℝ V = Module.finrank ℝ W := e.finrank_eq
  refine ⟨let _ := hA.1; e.finiteDimensional, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · have hli := hA.2.1 S (hdim ▸ hS)
    rw [linearIndependent_iff_surjective_pi] at hli ⊢
    intro u
    obtain ⟨v, hv⟩ := hli u
    refine ⟨e v, funext fun i ↦ ?_⟩
    simpa [HyperplaneArrangement.mapAffineFamily] using congrFun hv i
  · have hemp := hA.2.2 S (hdim.symm ▸ hS)
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have hyV : e.symm y ∈ ⋂ i ∈ S, {x : V | eval (A i) x = 0} := by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, eval_mapAffineFamily] at hy ⊢
      exact hy
    rw [hemp] at hyV
    exact hyV

/-- An affine arrangement pushed forward along a linear equivalence is simple if and only if the
original arrangement is simple. -/
@[simp]
theorem isSimpleAffine_mapAffineFamily_iff
    (e : V ≃ₗ[ℝ] W) (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    IsSimpleAffine (mapAffineFamily e A) ↔ IsSimpleAffine A :=
  ⟨fun h ↦ by simpa [mapAffineFamily_trans] using h.mapAffineFamily e.symm,
    fun h ↦ h.mapAffineFamily e⟩

/-- In a simple affine arrangement on `V`, every subset `S` of at most `finrank ℝ V` hyperplanes
has a nonempty common intersection flat. -/
theorem exists_eval_eq_zero_of_isSimpleAffine
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {S : Finset ι}
    (hS : S.card ≤ Module.finrank ℝ V) :
    ∃ x : V, ∀ i ∈ S, eval (A i) x = 0 := by
  have hsurj := (linearIndependent_iff_surjective_pi (fun i : S ↦ (A i.val).1)).mp (hA.2.1 S hS)
  obtain ⟨x, hx⟩ := hsurj (fun i : S ↦ (A i.val).2)
  refine ⟨x, fun i hi ↦ ?_⟩
  rw [eval_def, sub_eq_zero]
  exact congrFun hx ⟨i, hi⟩

/-- In a simple affine arrangement on `V`, the direction subspace `⨅ i ∈ S, ker (A i).1` of the
intersection of any subset `S` of at most `finrank ℝ V` hyperplanes has dimension
`finrank ℝ V - S.card`. -/
theorem finrank_iInf_ker_of_isSimpleAffine [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {S : Finset ι}
    (hS : S.card ≤ Module.finrank ℝ V) :
    Module.finrank ℝ ↥(⨅ i ∈ S, LinearMap.ker (A i).1) = Module.finrank ℝ V - S.card := by
  let Φ : V →ₗ[ℝ] (S → ℝ) := LinearMap.pi (fun i : S ↦ (A i.val).1)
  have hsurj : Function.Surjective Φ :=
    (linearIndependent_iff_surjective_pi (fun i : S ↦ (A i.val).1)).mp (hA.2.1 S hS)
  have hker : (⨅ i ∈ S, LinearMap.ker (A i).1) = LinearMap.ker Φ := by
    ext x
    simp [Φ, Submodule.mem_iInf, LinearMap.mem_ker, funext_iff]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe] at hrn
  rw [hker]
  omega

/-- In a simple affine arrangement on `V`, every subset `S` of exactly `finrank ℝ V` hyperplanes
intersects in a unique point of `V`. -/
theorem existsUnique_eval_eq_zero_of_isSimpleAffine [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {S : Finset ι}
    (hS : S.card = Module.finrank ℝ V) :
    ∃! x : V, ∀ i ∈ S, eval (A i) x = 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_eval_eq_zero_of_isSimpleAffine hA hS.le
  have hfin := finrank_iInf_ker_of_isSimpleAffine hA hS.le
  rw [hS, Nat.sub_self] at hfin
  have hbot : (⨅ i ∈ S, LinearMap.ker (A i).1) = ⊥ := Submodule.finrank_eq_zero.mp hfin
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  have hmem : y - x₀ ∈ ⨅ i ∈ S, LinearMap.ker (A i).1 := by
    rw [Submodule.mem_iInf]
    intro i; rw [Submodule.mem_iInf]; intro hi
    rw [LinearMap.mem_ker, ← eval_sub_eq, hy i hi, hx₀ i hi, sub_self]
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

/-- When `finrank ℝ V ≤ Fintype.card ι`, an affine hyperplane arrangement `A` is simple if and only
if every `finrank ℝ V` hyperplanes intersect in a unique point and no `finrank ℝ V + 1` hyperplanes
have a common point. -/
theorem isSimpleAffine_iff_unique_inter_of_le [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hd : Module.finrank ℝ V ≤ Fintype.card ι) :
    IsSimpleAffine A ↔
      (∀ S : Finset ι, S.card = Module.finrank ℝ V →
        ∃! x : V, ∀ i ∈ S, eval (A i) x = 0) ∧
      (∀ S : Finset ι, S.card = Module.finrank ℝ V + 1 →
        ¬ ∃ x : V, ∀ i ∈ S, eval (A i) x = 0) := by
  classical
  constructor
  · intro hA
    refine ⟨fun S hS ↦ existsUnique_eval_eq_zero_of_isSimpleAffine hA hS, fun S hS ⟨x, hx⟩ ↦ ?_⟩
    have hemp := hA.2.2 S (by omega)
    have hmem : x ∈ ⋂ i ∈ S, {x : V | eval (A i) x = 0} := by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hx
    rw [hemp] at hmem
    exact hmem
  · rintro ⟨huniq, hemp⟩
    refine ⟨inferInstance, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
    · have huniv : Module.finrank ℝ V ≤ #(Finset.univ : Finset ι) := by simpa using hd
      obtain ⟨T, hST, -, hTcard⟩ :=
        Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS huniv
      obtain ⟨x₀, hx₀, hx₀_uniq⟩ := huniq T hTcard
      let Φ : V →ₗ[ℝ] (T → ℝ) := LinearMap.pi (fun j : T ↦ (A j.val).1)
      have hinj : Function.Injective Φ := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hy : ∀ j ∈ T, eval (A j) (x₀ + v) = 0 := fun j hj ↦ by
          have hvj : (A j).1 v = 0 := congrFun hv ⟨j, hj⟩
          rw [eval_def, map_add, hvj, add_zero, ← eval_def, hx₀ j hj]
        simpa using hx₀_uniq (x₀ + v) hy
      have hsurj : Function.Surjective Φ := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_coe, hTcard]
      have hliT : LinearIndependent ℝ (fun j : T ↦ (A j.val).1) :=
        (linearIndependent_iff_surjective_pi _).mpr hsurj
      let inc : S → T := fun i ↦ ⟨i.val, hST i.property⟩
      have hinc : Function.Injective inc := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      exact hliT.comp inc hinc
    · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hS)
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx
      exact hemp T hTcard ⟨x, fun i hi ↦ hx i (hTS hi)⟩

end SimpleAffine

/-! ### Vanishing hyperplane sets, face codimension, and flat restriction -/

section FlatRestriction

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma sign_add_eq_of_abs_lt {a b : ℝ} (ha : a ≠ 0) (hab : |b| < |a|) :
    SignType.sign (a + b) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at hab; rw [sign_neg h, sign_neg (by linarith [(abs_lt.mp hab).2])]
  · rw [abs_of_pos h] at hab; rw [sign_pos h, sign_pos (by linarith [(abs_lt.mp hab).1])]

/-- The finite set of indices of hyperplanes in `A` that vanish identically on a face
`F : Face A`. -/
noncomputable def zeroSet [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) : Finset ι :=
  Finset.univ.filter (fun i ↦ signOfFace A F i = 0)

lemma zeroSet_def [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) :
    zeroSet A F = Finset.univ.filter (fun i ↦ signOfFace A F i = 0) := rfl

@[simp, grind =]
lemma mem_zeroSet_iff [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) (i : ι) :
    i ∈ zeroSet A F ↔ signOfFace A F i = 0 := by
  simp [zeroSet_def]

lemma mem_zeroSet_iff_of_mem [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {F : Face A} {x : V}
    (hx : x ∈ F.val) (i : ι) :
    i ∈ zeroSet A F ↔ eval (A i) x = 0 := by
  rw [mem_zeroSet_iff, signOfFace_eq_signVector hx, signVector_apply, sign_eq_zero_iff]

/-- For every face `F` of any finite real affine hyperplane arrangement `A`, the direction
subspace `vectorSpan ℝ F.1` equals the intersection of the kernels of the hyperplanes in
`zeroSet A F`. -/
theorem vectorSpan_face_eq_iInf_ker [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) :
    vectorSpan ℝ F.val = ⨅ i ∈ zeroSet A F, LinearMap.ker (A i).1 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [le_iInf₂_iff]
    intro i hi v hv
    rw [LinearMap.mem_ker]
    rw [← faceOfSign_signOfFace A F] at hv
    exact map_eq_zero_of_mem_vectorSpan_faceOfSign A (signOfFace A F)
      ((mem_zeroSet_iff A F i).mp hi) hv
  · intro v hv
    obtain ⟨x₀, hx₀⟩ := F.property.1
    let nz : Finset ι := Finset.univ.filter (fun i ↦ eval (A i) x₀ ≠ 0)
    let rad : ι → ℝ := fun i ↦ |eval (A i) x₀| / (2 * (|(A i).1 v| + 1))
    let S : Finset ℝ := insert 1 (nz.image rad)
    let t : ℝ := S.min' (Finset.insert_nonempty 1 _) / 2
    have hmin_pos : 0 < S.min' (Finset.insert_nonempty 1 _) := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact zero_lt_one
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr'
        have hne : eval (A i) x₀ ≠ 0 := (Finset.mem_filter.mp hi).2
        have habs : 0 < |eval (A i) x₀| := abs_pos.mpr hne
        positivity
    have ht_pos : 0 < t := half_pos hmin_pos
    have hxt : x₀ + t • v ∈ F.val := by
      have hF : F.val = faceOfPoint A x₀ := by rw [← coe_faceAt, faceAt_eq_of_mem hx₀]
      rw [hF, mem_faceOfPoint_iff]; funext i
      rw [signVector_apply, signVector_apply, eval_add_smul]
      by_cases hi0 : eval (A i) x₀ = 0
      · have hiZ : i ∈ zeroSet A F := (mem_zeroSet_iff_of_mem hx₀ i).mpr hi0
        have hv0 : (A i).1 v = 0 := by
          rw [Submodule.mem_iInf] at hv
          exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hv i) hiZ)
        rw [hi0, hv0, mul_zero, add_zero]
      · have hinz : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
        have hlt_rad : t < rad i := by
          have hle := Finset.min'_le S (rad i)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad hinz))
          dsimp only [t]; linarith
        have hden : 0 < 2 * (|(A i).1 v| + 1) := by positivity
        have hbd : t * (2 * (|(A i).1 v| + 1)) < |eval (A i) x₀| :=
          (lt_div_iff₀ hden).mp hlt_rad
        have habs_lt : |t * (A i).1 v| < |eval (A i) x₀| := by
          rw [abs_mul, abs_of_pos ht_pos]; nlinarith
        exact sign_add_eq_of_abs_lt hi0 habs_lt
    have htv : t • v ∈ vectorSpan ℝ F.val := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxt hx₀
    have hsm := (vectorSpan ℝ F.val).smul_mem t⁻¹ htv
    rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsm

/-- The affine dimension of any face `F` of a finite arrangement `A` equals the `finrank` of
`⨅ i ∈ zeroSet A F, LinearMap.ker (A i).1`. -/
theorem faceDim_eq_finrank_iInf_ker [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) :
    faceDim F.val = Module.finrank ℝ ↥(⨅ i ∈ zeroSet A F, LinearMap.ker (A i).1) := by
  rw [faceDim_def, vectorSpan_face_eq_iInf_ker]

/-- In a finite simple affine arrangement `A`, at most `finrank ℝ V` hyperplanes vanish on any
face `F`. -/
theorem card_zeroSet_le_finrank [Fintype ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) (F : Face A) :
    (zeroSet A F).card ≤ Module.finrank ℝ V := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := F.property.1
  have hemp := hA.2.2 (zeroSet A F) hlt
  have hmem : x ∈ ⋂ i ∈ zeroSet A F, {x : V | eval (A i) x = 0} := by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact fun i hi ↦ (mem_zeroSet_iff_of_mem hx i).mp hi
  rw [hemp] at hmem
  exact hmem

/-- In a finite simple affine arrangement `A`, the affine dimension of every face `F` equals
`finrank ℝ V - (zeroSet A F).card`. -/
theorem faceDim_eq_finrank_sub_card_zeroSet [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) (F : Face A) :
    faceDim F.val = Module.finrank ℝ V - (zeroSet A F).card := by
  rw [faceDim_eq_finrank_iInf_ker,
    finrank_iInf_ker_of_isSimpleAffine hA (card_zeroSet_le_finrank hA F)]

/-- For `p ≤ finrank ℝ V`, a face `F` of a finite simple affine arrangement `A` has affine
dimension `p` if and only if `(zeroSet A F).card = finrank ℝ V - p`. -/
theorem faceDim_eq_iff_card_zeroSet_eq [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) (F : Face A) {p : ℕ}
    (hp : p ≤ Module.finrank ℝ V) :
    faceDim F.val = p ↔ (zeroSet A F).card = Module.finrank ℝ V - p := by
  have hle := card_zeroSet_le_finrank hA F
  rw [faceDim_eq_finrank_sub_card_zeroSet hA F]
  omega

/-- A face `F` of a finite simple affine arrangement `A` has full dimension `finrank ℝ V` if and
only if no hyperplane of `A` vanishes on `F` (`zeroSet A F = ∅`). -/
theorem faceDim_eq_finrank_iff_zeroSet_eq_empty [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) (F : Face A) :
    faceDim F.val = Module.finrank ℝ V ↔ zeroSet A F = ∅ := by
  rw [faceDim_eq_iff_card_zeroSet_eq hA F le_rfl, Nat.sub_self, Finset.card_eq_zero]

/-- Restriction of an affine hyperplane arrangement `A` to the intersection flat passing through
`x₀ : V` with direction subspace `W = ⨅ i ∈ S, LinearMap.ker (A i).1`, indexed by `{i : ι // i ∉ S}`
and parametrized by `w ↦ x₀ + w.1`. -/
def restrictToFlat (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (S : Finset ι) (x₀ : V) :
    {i : ι // i ∉ S} → (↥(⨅ i ∈ S, LinearMap.ker (A i).1) →ₗ[ℝ] ℝ) × ℝ :=
  fun j ↦ ((A j.val).1.comp (⨅ i ∈ S, LinearMap.ker (A i).1).subtype, -eval (A j.val) x₀)

lemma restrictToFlat_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (S : Finset ι) (x₀ : V) :
    restrictToFlat A S x₀ =
      fun j ↦ ((A j.val).1.comp (⨅ i ∈ S, LinearMap.ker (A i).1).subtype, -eval (A j.val) x₀) := rfl

@[simp, grind =]
lemma eval_restrictToFlat (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (S : Finset ι) (x₀ : V)
    (j : {i : ι // i ∉ S}) (w : ↥(⨅ i ∈ S, LinearMap.ker (A i).1)) :
    eval (restrictToFlat A S x₀ j) w = eval (A j.val) (x₀ + w.val) := by
  simp only [restrictToFlat_def, eval_def, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
  ring

/-- Restricting a simple affine arrangement `A` to the intersection flat of any `S : Finset ι` with
`S.card ≤ finrank ℝ V` at a common zero `x₀` yields a simple affine arrangement on
`⨅ i ∈ S, LinearMap.ker (A i).1`. -/
theorem IsSimpleAffine.restrictToFlat [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {S : Finset ι}
    (hS : S.card ≤ Module.finrank ℝ V) {x₀ : V} (hx₀ : ∀ i ∈ S, eval (A i) x₀ = 0) :
    IsSimpleAffine (HyperplaneArrangement.restrictToFlat A S x₀) := by
  classical
  have hdimW : Module.finrank ℝ ↥(⨅ i ∈ S, LinearMap.ker (A i).1) =
      Module.finrank ℝ V - S.card :=
    finrank_iInf_ker_of_isSimpleAffine hA hS
  refine ⟨inferInstance, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · rw [hdimW] at hT
    let T' : Finset ι := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint S T' := Finset.disjoint_right.mpr fun k hk ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hk; exact j.property
    have hcard : (S ∪ T').card ≤ Module.finrank ℝ V := by
      rw [Finset.card_union_of_disjoint hdisj]
      have hTc : T'.card = T.card := Finset.card_map _
      omega
    have hsurj := (linearIndependent_iff_surjective_pi (fun k : ↥(S ∪ T') ↦ (A k.val).1)).mp
      (hA.2.1 (S ∪ T') hcard)
    rw [linearIndependent_iff_surjective_pi]
    intro u
    let target : ↥(S ∪ T') → ℝ := fun k ↦
      if hk : k.val ∈ T' then
        let j : {i : ι // i ∉ S} := ⟨k.val, Finset.disjoint_right.mp hdisj hk⟩
        have hjT : j ∈ T := by
          obtain ⟨j', hj'T, hj'eq⟩ := Finset.mem_map.mp hk
          have heq : j' = j := Subtype.ext hj'eq
          exact heq ▸ hj'T
        u ⟨j, hjT⟩
      else 0
    obtain ⟨v, hv⟩ := hsurj target
    have hvW : v ∈ ⨅ i ∈ S, LinearMap.ker (A i).1 := by
      rw [Submodule.mem_iInf]; intro i; rw [Submodule.mem_iInf]; intro hiS
      rw [LinearMap.mem_ker]
      have hk : i ∈ S ∪ T' := Finset.mem_union_left T' hiS
      have hnotT' : i ∉ T' := Finset.disjoint_left.mp hdisj hiS
      have hval := congrFun hv ⟨i, hk⟩
      simpa [target, hnotT'] using hval
    refine ⟨⟨v, hvW⟩, funext fun j ↦ ?_⟩
    have hjT' : j.val.val ∈ T' := Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩
    have hk : j.val.val ∈ S ∪ T' := Finset.mem_union_right S hjT'
    have hval := congrFun hv ⟨j.val.val, hk⟩
    simpa [HyperplaneArrangement.restrictToFlat, target, hjT'] using hval
  · rw [hdimW] at hT
    let T' : Finset ι := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint S T' := Finset.disjoint_right.mpr fun k hk ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hk; exact j.property
    have hcard : Module.finrank ℝ V < (S ∪ T').card := by
      rw [Finset.card_union_of_disjoint hdisj]
      have hTc : T'.card = T.card := Finset.card_map _
      omega
    have hemp := hA.2.2 (S ∪ T') hcard
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, eval_restrictToFlat] at hw
    have hxmem : x₀ + w.val ∈ ⋂ k ∈ S ∪ T', {x : V | eval (A k) x = 0} := by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro k hk
      rcases Finset.mem_union.mp hk with hkS | hkT'
      · have hw0 : (A k).1 w.val = 0 := by
          have hw_mem : w.val ∈ ⨅ i ∈ S, LinearMap.ker (A i).1 := w.property
          rw [Submodule.mem_iInf] at hw_mem
          exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hw_mem k) hkS)
        rw [eval_def, map_add, hw0, add_zero, ← eval_def, hx₀ k hkS]
      · obtain ⟨j, hjT, rfl⟩ := Finset.mem_map.mp hkT'
        exact hw j hjT
    rw [hemp] at hxmem
    exact hxmem

/-- Bijection between the faces `F : Face A` of a simple affine arrangement having vanishing set
`zeroSet A F = S` and the top-dimensional (`finrank ℝ V - S.card`-dimensional) chambers of the
restricted arrangement `restrictToFlat A S x₀`. -/
noncomputable def faceZeroSetEquiv [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {S : Finset ι}
    (hS : S.card ≤ Module.finrank ℝ V) {x₀ : V} (hx₀ : ∀ i ∈ S, eval (A i) x₀ = 0) :
    {F : Face A // zeroSet A F = S} ≃
      FaceOfDim (restrictToFlat A S x₀) (Module.finrank ℝ V - S.card) := by
  classical
  let W : Submodule ℝ V := ⨅ i ∈ S, LinearMap.ker (A i).1
  let B := restrictToFlat A S x₀
  have hB : IsSimpleAffine B := hA.restrictToFlat hS hx₀
  have hdimW : Module.finrank ℝ W = Module.finrank ℝ V - S.card :=
    finrank_iInf_ker_of_isSimpleAffine hA hS
  let toFun : {F : Face A // zeroSet A F = S} →
      FaceOfDim B (Module.finrank ℝ V - S.card) := fun F ↦
    let x := F.val.property.1.choose
    have hx : x ∈ F.val.val := F.val.property.1.choose_spec
    have hxW : x - x₀ ∈ W := by
      rw [Submodule.mem_iInf]; intro i; rw [Submodule.mem_iInf]; intro hiS
      have hi0 : eval (A i) x = 0 := (mem_zeroSet_iff_of_mem hx i).mp (F.property.symm ▸ hiS)
      rw [LinearMap.mem_ker, ← eval_sub_eq, hi0, hx₀ i hiS, sub_self]
    ⟨faceAt B ⟨x - x₀, hxW⟩, by
      rw [← hdimW, faceDim_eq_finrank_iff_zeroSet_eq_empty hB, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hj0 : eval (B j) ⟨x - x₀, hxW⟩ = 0 :=
        (mem_zeroSet_iff_of_mem (self_mem_faceOfPoint B _) j).mp hj
      rw [eval_restrictToFlat, add_sub_cancel] at hj0
      have hjZ : j.val ∈ zeroSet A F.val := (mem_zeroSet_iff_of_mem hx j.val).mpr hj0
      rw [F.property] at hjZ
      exact j.property hjZ⟩
  refine Equiv.ofBijective toFun ⟨fun F₁ F₂ hEq ↦ ?_, fun H ↦ ?_⟩
  · apply Subtype.ext
    apply signOfFace_injective A
    have hB_eq : signOfFace B (toFun F₁).val = signOfFace B (toFun F₂).val :=
      congrArg (fun X ↦ signOfFace B X.val) hEq
    have hx₁ : F₁.val.property.1.choose ∈ F₁.val.val := F₁.val.property.1.choose_spec
    have hx₂ : F₂.val.property.1.choose ∈ F₂.val.val := F₂.val.property.1.choose_spec
    funext i
    by_cases hiS : i ∈ S
    · have h1 : signOfFace A F₁.val i = 0 :=
        (mem_zeroSet_iff A F₁.val i).mp (F₁.property.symm ▸ hiS)
      have h2 : signOfFace A F₂.val i = 0 :=
          (mem_zeroSet_iff A F₂.val i).mp (F₂.property.symm ▸ hiS)
      rw [h1, h2]
    · have hj := congrFun hB_eq ⟨i, hiS⟩
      simp only [toFun, signOfFace_faceAt, signVector_apply, B, eval_restrictToFlat,
        add_sub_cancel] at hj
      rw [signOfFace_eq_signVector hx₁, signOfFace_eq_signVector hx₂,
        signVector_apply, signVector_apply]
      exact hj
  · obtain ⟨w, hw⟩ := H.val.property.1
    have hH0 : zeroSet B H.val = ∅ :=
      (faceDim_eq_finrank_iff_zeroSet_eq_empty hB H.val).mp (H.property.trans hdimW.symm)
    have hzeroA : zeroSet A (faceAt A (x₀ + w.val)) = S := by
      ext i
      rw [mem_zeroSet_iff_of_mem (self_mem_faceOfPoint A _)]
      by_cases hiS : i ∈ S
      · simp only [hiS, iff_true]
        have hw0 : (A i).1 w.val = 0 := by
          have hw_mem : w.val ∈ ⨅ j ∈ S, LinearMap.ker (A j).1 := w.property
          rw [Submodule.mem_iInf] at hw_mem
          exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hw_mem i) hiS)
        rw [eval_def, map_add, hw0, add_zero, ← eval_def, hx₀ i hiS]
      · simp only [hiS, iff_false]
        intro hi0
        have hmem : (⟨i, hiS⟩ : {i : ι // i ∉ S}) ∈ zeroSet B H.val :=
          (mem_zeroSet_iff_of_mem hw ⟨i, hiS⟩).mpr (by simpa [B, eval_restrictToFlat] using hi0)
        rw [hH0] at hmem
        exact Finset.notMem_empty _ hmem
    refine ⟨⟨faceAt A (x₀ + w.val), hzeroA⟩, ?_⟩
    apply FaceOfDim.ext
    apply signOfFace_injective B
    have hx : (faceAt A (x₀ + w.val)).property.1.choose ∈ (faceAt A (x₀ + w.val)).val :=
      (faceAt A (x₀ + w.val)).property.1.choose_spec
    have hA_eq := (signOfFace_eq_signVector hx).symm.trans (signOfFace_faceAt A (x₀ + w.val))
    rw [signOfFace_eq_signVector hw]
    funext j
    have hj := congrFun hA_eq j.val
    simpa [toFun, B, signVector_apply, eval_restrictToFlat, add_sub_cancel] using hj

/-- Bijection between the `p`-dimensional faces `F : FaceOfDim A p` with `zeroSet A F.1 = S`
(where `S.card = finrank ℝ V - p`) and the `p`-dimensional chambers of `restrictToFlat A S x₀`. -/
noncomputable def faceOfDimZeroSetEquiv [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {p : ℕ} (hp : p ≤ Module.finrank ℝ V)
    {S : Finset ι} (hS : S.card = Module.finrank ℝ V - p)
    {x₀ : V} (hx₀ : ∀ i ∈ S, eval (A i) x₀ = 0) :
    {F : FaceOfDim A p // zeroSet A F.val = S} ≃ FaceOfDim (restrictToFlat A S x₀) p :=
  have hSle : S.card ≤ Module.finrank ℝ V := by omega
  have hsub : Module.finrank ℝ V - S.card = p := by omega
  (({ toFun := fun F ↦ ⟨F.val.val, F.property⟩
      invFun := fun F ↦
        ⟨⟨F.val, (faceDim_eq_iff_card_zeroSet_eq hA F.val hp).mpr
          ((congrArg Finset.card F.property).trans hS)⟩, F.property⟩
      left_inv := fun _ ↦ Subtype.ext (FaceOfDim.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl } :
      {F : FaceOfDim A p // zeroSet A F.val = S} ≃ {F : Face A // zeroSet A F = S}).trans
    ((faceZeroSetEquiv hA hSle hx₀).trans
      { toFun := fun H ↦ ⟨H.val, H.property.trans hsub⟩
        invFun := fun H ↦ ⟨H.val, H.property.trans hsub.symm⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }))

end FlatRestriction

/-! ### Edelsbrunner–Zaslavsky exact cell enumeration -/

section CellEnumeration

variable {ι ι' V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma sign_const_of_forall_ne_zero {h : (V →ₗ[ℝ] ℝ) × ℝ} {S : Set V} (hconv : Convex ℝ S)
    (hne : ∀ z ∈ S, eval h z ≠ 0) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    SignType.sign (eval h y) = SignType.sign (eval h x) := by
  have hcontra : ∀ u v, u ∈ S → v ∈ S → eval h u < 0 → 0 < eval h v → False :=
    fun u v hu hv hult hvgt ↦ by
      let d := eval h v - eval h u
      have hd : 0 < d := by linarith
      have hab : eval h v / d + -eval h u / d = 1 := by
        dsimp only [d]; rw [← add_div, sub_eq_add_neg]; exact div_self hd.ne'
      refine hne ((eval h v / d) • u + (-eval h u / d) • v) (hconv hu hv
        (div_nonneg hvgt.le hd.le) (div_nonneg (by linarith) hd.le) hab) ?_
      rw [eval_convex_combo h hab, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      dsimp only [d]; rw [mul_comm (eval h v), neg_mul, sub_eq_add_neg, add_neg_cancel, zero_div]
  rcases lt_or_gt_of_ne (hne y hy) with hylt | hygt <;>
    rcases lt_or_gt_of_ne (hne x hx) with hxlt | hxgt
  · rw [sign_neg hylt, sign_neg hxlt]
  · exact (hcontra y x hy hx hylt hxgt).elim
  · exact (hcontra x y hx hy hxlt hygt).elim
  · rw [sign_pos hygt, sign_pos hxgt]

private lemma card_faceOfDim_equiv [Finite ι] [Finite ι']
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (e : ι' ≃ ι) (k : ℕ) :
    Fintype.card (FaceOfDim (A ∘ e) k) = Fintype.card (FaceOfDim A k) := by
  have hface_iff : ∀ S : Set V, IsFace (A ∘ e) S ↔ IsFace A S := fun S ↦ by
    rw [isFace_iff_exists_point, isFace_iff_exists_point]
    exact exists_congr fun x ↦ by
      rw [show faceOfPoint (A ∘ e) x = faceOfPoint A x from by
        ext y; simp only [mem_faceOfPoint_iff, funext_iff, signVector_apply, Function.comp_apply]
        exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i' ↦ h (e i')⟩]
  exact Fintype.card_congr
    { toFun := fun F ↦ ⟨⟨F.val.val, (hface_iff F.val.val).mp F.val.property⟩, F.property⟩
      invFun := fun F ↦ ⟨⟨F.val.val, (hface_iff F.val.val).mpr F.val.property⟩, F.property⟩
      left_inv := fun _ ↦ FaceOfDim.ext (Face.ext rfl)
      right_inv := fun _ ↦ FaceOfDim.ext (Face.ext rfl) }

private lemma card_splitChambers_eq [Finite ι] [FiniteDimensional ℝ V]
    {A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A)
    (hd : 1 ≤ Module.finrank ℝ V) {x₀ : V} (hx₀ : eval (A none) x₀ = 0)
    (splitG : Finset (FaceOfDim (A ∘ Option.some) (Module.finrank ℝ V)))
    (hsplitG : ∀ G, G ∈ splitG ↔ ∃ x ∈ G.val.val, eval (A none) x = 0) :
    splitG.card =
      Fintype.card (FaceOfDim (restrictToFlat A ({none} : Finset (Option ι)) x₀)
        (Module.finrank ℝ V - 1)) := by
  classical
  let _ := Fintype.ofFinite ι
  let D := Module.finrank ℝ V
  have hA' : IsSimpleAffine (A ∘ Option.some) := hA.comp_injective (Option.some_injective _)
  let coarsenSplit : {F : Face A // zeroSet A F = ({none} : Finset (Option ι))} → splitG :=
    fun F ↦
      let z := F.val.property.1.choose
      have hzF : z ∈ F.val.val := F.val.property.1.choose_spec
      have hz0 : eval (A none) z = 0 :=
        (mem_zeroSet_iff_of_mem hzF none).mp (F.property.symm ▸ Finset.mem_singleton_self none)
      have hdimG : faceDim (coarsenFace A Option.some F.val).val = D := by
        rw [faceDim_eq_finrank_iff_zeroSet_eq_empty hA', Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hzG : z ∈ (coarsenFace A Option.some F.val).val :=
          subset_coarsenFace A Option.some F.val hzF
        have h0 : eval (A (some i)) z = 0 := (mem_zeroSet_iff_of_mem hzG i).mp hi
        have hm : some i ∈ ({none} : Finset (Option ι)) := by
          have hmZ : some i ∈ zeroSet A F.val := (mem_zeroSet_iff_of_mem hzF (some i)).mpr h0
          rwa [F.property] at hmZ
        simp at hm
      ⟨⟨coarsenFace A Option.some F.val, hdimG⟩,
        (hsplitG _).mpr ⟨z, subset_coarsenFace A Option.some F.val hzF, hz0⟩⟩
  have hbij : Function.Bijective coarsenSplit := by
    refine ⟨fun F₁ F₂ hEq ↦ ?_, fun G ↦ ?_⟩
    · apply Subtype.ext
      apply signOfFace_injective A
      have hc : coarsenFace A Option.some F₁.val = coarsenFace A Option.some F₂.val :=
        congrArg (fun X ↦ X.val.val) hEq
      have hz₁ : F₁.val.property.1.choose ∈ F₁.val.val := F₁.val.property.1.choose_spec
      have hz₂ : F₂.val.property.1.choose ∈ F₂.val.val := F₂.val.property.1.choose_spec
      have hz₁G : F₁.val.property.1.choose ∈ (coarsenFace A Option.some F₁.val).val :=
        subset_coarsenFace A Option.some F₁.val hz₁
      have hz₂G : F₂.val.property.1.choose ∈ (coarsenFace A Option.some F₁.val).val :=
        hc.symm ▸ subset_coarsenFace A Option.some F₂.val hz₂
      funext o
      cases o with
      | none =>
        have h1 : signOfFace A F₁.val none = 0 :=
          (mem_zeroSet_iff A F₁.val none).mp (F₁.property.symm ▸ Finset.mem_singleton_self none)
        have h2 : signOfFace A F₂.val none = 0 :=
          (mem_zeroSet_iff A F₂.val none).mp (F₂.property.symm ▸ Finset.mem_singleton_self none)
        rw [h1, h2]
      | some i =>
        rw [signOfFace_eq_signVector hz₁, signOfFace_eq_signVector hz₂]
        exact congrFun ((signOfFace_eq_signVector hz₁G).symm.trans
          (signOfFace_eq_signVector hz₂G)) i
    · obtain ⟨z, hzG, hz0⟩ := (hsplitG G.val).mp G.property
      have hG_empty : zeroSet (A ∘ Option.some) G.val.val = ∅ :=
        (faceDim_eq_finrank_iff_zeroSet_eq_empty hA' G.val.val).mp G.val.property
      have hzset : zeroSet A (faceAt A z) = ({none} : Finset (Option ι)) := by
        ext o
        rw [mem_zeroSet_iff_of_mem (self_mem_faceOfPoint A z), Finset.mem_singleton]
        cases o with
        | none => simp [hz0]
        | some i =>
          simp only [reduceCtorEq, iff_false]
          intro h0
          have hm : i ∈ zeroSet (A ∘ Option.some) G.val.val :=
            (mem_zeroSet_iff_of_mem hzG i).mpr h0
          rw [hG_empty] at hm
          exact Finset.notMem_empty _ hm
      refine ⟨⟨faceAt A z, hzset⟩, ?_⟩
      apply Subtype.ext; apply FaceOfDim.ext; dsimp only [coarsenSplit]
      rw [coarsenFace_faceAt]
      exact faceAt_eq_of_mem hzG
  have hS1 : ({none} : Finset (Option ι)).card ≤ D := by simpa using hd
  have hx₀S : ∀ o ∈ ({none} : Finset (Option ι)), eval (A o) x₀ = 0 := by
    intro o ho; rw [Finset.mem_singleton.mp ho]; exact hx₀
  have hcard_eq := Fintype.card_congr
    ((Equiv.ofBijective coarsenSplit hbij).symm.trans (faceZeroSetEquiv hA hS1 hx₀S))
  simpa [Fintype.card_coe] using hcard_eq

private lemma card_faceOfDim_top_option_of_isSimpleAffine [Finite ι] [FiniteDimensional ℝ V]
    {A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A)
    (hd : 1 ≤ Module.finrank ℝ V) {x₀ : V} (hx₀ : eval (A none) x₀ = 0) :
    Fintype.card (FaceOfDim A (Module.finrank ℝ V)) =
      Fintype.card (FaceOfDim (A ∘ Option.some) (Module.finrank ℝ V)) +
        Fintype.card (FaceOfDim (restrictToFlat A ({none} : Finset (Option ι)) x₀)
          (Module.finrank ℝ V - 1)) := by
  classical
  let _ := Fintype.ofFinite ι
  set D := Module.finrank ℝ V
  have hA' : IsSimpleAffine (A ∘ Option.some) := hA.comp_injective (Option.some_injective _)
  have hf_ne : (A none).1 ≠ 0 := by
    intro h0
    have hli := hA.2.1 ({none} : Finset (Option ι)) (by simpa using hd)
    exact hli.ne_zero ⟨none, Finset.mem_singleton_self none⟩ h0
  obtain ⟨u, hu⟩ : ∃ u : V, (A none).1 u ≠ 0 := by
    by_contra h; push Not at h; exact hf_ne (LinearMap.ext h)
  let splitG : Finset (FaceOfDim (A ∘ Option.some) D) :=
    Finset.univ.filter fun G ↦ ∃ x ∈ G.val.val, eval (A none) x = 0
  have hfib_sum :
      Fintype.card (FaceOfDim A D) =
        ∑ G : FaceOfDim (A ∘ Option.some) D,
          #{F : FaceOfDim A D | coarsenFace A Option.some F.val = G.val} := by
    let g : FaceOfDim A D → FaceOfDim (A ∘ Option.some) D := fun F ↦
      ⟨coarsenFace A Option.some F.val, by
        have hsub : F.val.val ⊆ (coarsenFace A Option.some F.val).val :=
          subset_coarsenFace A Option.some F.val
        have hle := faceDim_mono hsub
        rw [F.property] at hle
        exact le_antisymm (faceDim_le_finrank _) hle⟩
    rw [← Finset.card_univ (α := FaceOfDim A D), Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ FaceOfDim.ext h⟩
  have hperG : ∀ G : FaceOfDim (A ∘ Option.some) D,
      #{F : FaceOfDim A D | coarsenFace A Option.some F.val = G.val} =
        1 + if G ∈ splitG then 1 else 0 := by
    intro G
    have hG_empty : zeroSet (A ∘ Option.some) G.val = ∅ :=
      (faceDim_eq_finrank_iff_zeroSet_eq_empty hA' G.val).mp G.property
    have hG_nz : ∀ w ∈ G.val.val, ∀ i : ι, eval (A (some i)) w ≠ 0 := fun w hw i h0 ↦ by
      have hm : i ∈ zeroSet (A ∘ Option.some) G.val :=
        (mem_zeroSet_iff_of_mem hw i).mpr h0
      rw [hG_empty] at hm
      exact Finset.notMem_empty _ hm
    by_cases hG : G ∈ splitG
    · simp only [hG, ↓reduceIte]
      obtain ⟨z, hzG, hz0⟩ := (Finset.mem_filter.mp hG).2
      have htop : vectorSpan ℝ G.val.val = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [← faceDim_def, G.property])
      have huG : u ∈ vectorSpan ℝ G.val.val := htop.symm ▸ Submodule.mem_top
      obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G.val hzG huG
      have h1G := hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
      have h2G := hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
      obtain ⟨xp, hxpG, hxp, xm, hxmG, hxm⟩ :
          ∃ xp ∈ G.val.val, 0 < eval (A none) xp ∧ ∃ xm ∈ G.val.val, eval (A none) xm < 0 := by
        rcases lt_or_gt_of_ne hu with _ | _
        · exact ⟨_, h2G, by rw [eval_add_smul, hz0, zero_add]; nlinarith,
                 _, h1G, by rw [eval_add_smul, hz0, zero_add]; nlinarith⟩
        · exact ⟨_, h1G, by rw [eval_add_smul, hz0, zero_add]; nlinarith,
                 _, h2G, by rw [eval_add_smul, hz0, zero_add]; nlinarith⟩
      have hdim_pt : ∀ {w : V}, w ∈ G.val.val → eval (A none) w ≠ 0 →
          faceDim (faceAt A w).val = D := fun {w} hwG hwn ↦ by
        rw [faceDim_eq_finrank_iff_zeroSet_eq_empty hA, Finset.eq_empty_iff_forall_notMem]
        intro o ho
        have h0 : eval (A o) w = 0 := (mem_zeroSet_iff_of_mem (self_mem_faceOfPoint A w) o).mp ho
        cases o with
        | none => exact hwn h0
        | some i => exact hG_nz w hwG i h0
      let Fp : FaceOfDim A D := ⟨faceAt A xp, hdim_pt hxpG hxp.ne'⟩
      let Fm : FaceOfDim A D := ⟨faceAt A xm, hdim_pt hxmG hxm.ne⟩
      have hne_pm : Fp ≠ Fm := fun heq ↦ by
        have hs := (faceAt_eq_iff A xp xm).mp (congrArg Subtype.val heq)
        have hn := congrFun hs none
        simp [signVector_apply, sign_pos hxp, sign_neg hxm] at hn
      have hfib_eq : (Finset.univ.filter fun F : FaceOfDim A D ↦
          coarsenFace A Option.some F.val = G.val) = {Fp, Fm} := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hFc
          obtain ⟨w, hwF⟩ := F.val.property.1
          have hwG : w ∈ G.val.val :=
              ((coarsenFace_eq_iff_subset A Option.some F.val G.val).mp hFc) hwF
          have hF_empty : zeroSet A F.val = ∅ :=
            (faceDim_eq_finrank_iff_zeroSet_eq_empty hA F.val).mp F.property
          have hwn : eval (A none) w ≠ 0 := fun h0 ↦ by
            have hm : (none : Option ι) ∈ zeroSet A F.val :=
              (mem_zeroSet_iff_of_mem hwF none).mpr h0
            rw [hF_empty] at hm
            exact Finset.notMem_empty _ hm
          have hsome : ∀ v ∈ G.val.val, ∀ i : ι, signVector A w (some i) =
              signVector A v (some i) :=
            fun v hvG i ↦ congrFun ((signOfFace_eq_signVector hwG).symm.trans
              (signOfFace_eq_signVector hvG)) i
          rcases lt_or_gt_of_ne hwn with hlt | hgt
          · refine Or.inr (FaceOfDim.ext ?_)
            dsimp only [Fm]
            rw [← faceAt_eq_of_mem hwF, faceAt_eq_iff]; funext o; cases o with
            | none => simp [signVector_apply, sign_neg hlt, sign_neg hxm]
            | some i => exact hsome xm hxmG i
          · refine Or.inl (FaceOfDim.ext ?_)
            dsimp only [Fp]
            rw [← faceAt_eq_of_mem hwF, faceAt_eq_iff]; funext o; cases o with
            | none => simp [signVector_apply, sign_pos hgt, sign_pos hxp]
            | some i => exact hsome xp hxpG i
        · rintro (rfl | rfl)
          · dsimp only [Fp]; rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hxpG
          · dsimp only [Fm]; rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hxmG
      rw [hfib_eq, Finset.card_pair hne_pm]
    · simp only [hG, ↓reduceIte, add_zero]
      have hne0 : ∀ w ∈ G.val.val, eval (A none) w ≠ 0 := fun w hw h0 ↦
        hG (Finset.mem_filter.mpr ⟨Finset.mem_univ G, w, hw, h0⟩)
      obtain ⟨z, hzG⟩ := G.val.property.1
      have hdim_z : faceDim (faceAt A z).val = D := by
        rw [faceDim_eq_finrank_iff_zeroSet_eq_empty hA, Finset.eq_empty_iff_forall_notMem]
        intro o ho
        have h0 : eval (A o) z = 0 := (mem_zeroSet_iff_of_mem (self_mem_faceOfPoint A z) o).mp ho
        cases o with
        | none => exact hne0 z hzG h0
        | some i => exact hG_nz z hzG i h0
      let Fz : FaceOfDim A D := ⟨faceAt A z, hdim_z⟩
      have hfib_eq : (Finset.univ.filter fun F : FaceOfDim A D ↦
          coarsenFace A Option.some F.val = G.val) = {Fz} := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hFc
          obtain ⟨w, hwF⟩ := F.val.property.1
          have hwG : w ∈ G.val.val :=
              ((coarsenFace_eq_iff_subset A Option.some F.val G.val).mp hFc) hwF
          apply FaceOfDim.ext; dsimp only [Fz]
          rw [← faceAt_eq_of_mem hwF, faceAt_eq_iff]; funext o; cases o with
          | none => exact sign_const_of_forall_ne_zero G.val.property.convex hne0 hzG hwG
          | some i => exact congrFun ((signOfFace_eq_signVector hwG).symm.trans
              (signOfFace_eq_signVector hzG)) i
        · rintro rfl
          dsimp only [Fz]; rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hzG
      rw [hfib_eq, Finset.card_singleton]
  have hsum_eq :
      Fintype.card (FaceOfDim A D) =
        Fintype.card (FaceOfDim (A ∘ Option.some) D) + splitG.card := by
    rw [hfib_sum]
    calc ∑ G : FaceOfDim (A ∘ Option.some) D,
            #{F : FaceOfDim A D | coarsenFace A Option.some F.val = G.val}
      _ = ∑ G : FaceOfDim (A ∘ Option.some) D, (1 + if G ∈ splitG then 1 else 0) :=
          Finset.sum_congr rfl fun G _ ↦ hperG G
      _ = (∑ _ : FaceOfDim (A ∘ Option.some) D, 1) +
            (∑ G : FaceOfDim (A ∘ Option.some) D, if G ∈ splitG then 1 else 0) :=
          Finset.sum_add_distrib
      _ = Fintype.card (FaceOfDim (A ∘ Option.some) D) + splitG.card := by
          simp [Finset.sum_ite_mem]
  rw [hsum_eq, card_splitChambers_eq hA hd hx₀ splitG fun G ↦ by simp [splitG]]

private lemma choose_sum_recurrence (n d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), n.choose k + ∑ k ∈ Finset.range d, n.choose k =
      ∑ k ∈ Finset.range (d + 1), (n + 1).choose k := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.sum_range_succ' (fun k ↦ (n + 1).choose k) (d + 1), Nat.choose_zero_right,
      Finset.sum_range_succ' (fun k ↦ n.choose k) (d + 1), Nat.choose_zero_right]
    simp_rw [Nat.choose_succ_succ]
    rw [Finset.sum_add_distrib]
    ring

private lemma card_faceOfDim_top_fin_of_isSimpleAffine :
    ∀ (d n : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d → ∀ {A : Fin n → (V →ₗ[ℝ] ℝ) × ℝ}, IsSimpleAffine A →
        Fintype.card (FaceOfDim A d) = ∑ k ∈ Finset.range (d + 1), n.choose k
  | d, 0, V, _, _, _, hd, A, _ => by
    subst hd
    have hcar : (faceAt A 0).val = Set.univ := by
      ext x; simp only [coe_faceAt, mem_faceOfPoint_iff, Set.mem_univ, iff_true]
      funext i; exact Fin.elim0 i
    have hvs : vectorSpan ℝ (Set.univ : Set V) = ⊤ := Submodule.eq_top_iff'.mpr fun v ↦ by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (Set.mem_univ v) (Set.mem_univ (0 : V))
    have hdim0 : faceDim (faceAt A 0).val = Module.finrank ℝ V := by
      rw [faceDim_def, hcar, hvs, finrank_top]
    let f0 : FaceOfDim A (Module.finrank ℝ V) := ⟨faceAt A 0, hdim0⟩
    have huniv : (Finset.univ : Finset (FaceOfDim A (Module.finrank ℝ V))) = {f0} := by
      ext F
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      obtain ⟨x, hx⟩ := F.val.property.1
      apply FaceOfDim.ext; dsimp only [f0]
      rw [← faceAt_eq_of_mem hx, faceAt_eq_iff]; funext i; exact Fin.elim0 i
    have hcard1 : Fintype.card (FaceOfDim A (Module.finrank ℝ V)) = 1 := by
      rw [← Finset.card_univ, huniv, Finset.card_singleton]
    rw [hcard1, Finset.sum_range_succ', Nat.choose_zero_right]
    simp
  | 0, n + 1, V, _, _, _, hd, A, _ => by
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    have hdim0 : faceDim (faceAt A 0).val = 0 :=
      Nat.eq_zero_of_le_zero (hd ▸ faceDim_le_finrank _)
    let f0 : FaceOfDim A 0 := ⟨faceAt A 0, hdim0⟩
    have huniv : (Finset.univ : Finset (FaceOfDim A 0)) = {f0} := by
      ext F
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      obtain ⟨x, hx⟩ := F.val.property.1
      rw [Subsingleton.elim x 0] at hx
      exact FaceOfDim.ext (faceAt_eq_of_mem hx).symm
    rw [← Finset.card_univ, huniv, Finset.card_singleton]
    simp
  | d + 1, n + 1, V, _, _, _, hd, A, hA => by
    let e : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o ↦ o.elim 0 Fin.succ
        invFun := Fin.cases none some
        left_inv := fun o ↦ by cases o <;> rfl
        right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    have hAe : IsSimpleAffine (A ∘ e) := (isSimpleAffine_comp_equiv A e).mpr hA
    have hd1 : 1 ≤ Module.finrank ℝ V := by omega
    obtain ⟨x₀, hx₀⟩ := exists_eval_eq_zero_of_isSimpleAffine hAe
      (S := ({none} : Finset (Option (Fin n)))) (by simpa using hd1)
    have hx₀' : eval ((A ∘ e) none) x₀ = 0 := hx₀ none (Finset.mem_singleton_self none)
    rw [← card_faceOfDim_equiv A e (d + 1), ← hd,
      card_faceOfDim_top_option_of_isSimpleAffine hAe hd1 hx₀']
    have ih1 := card_faceOfDim_top_fin_of_isSimpleAffine (d + 1) n V hd
      (hAe.comp_injective (Option.some_injective _))
    let S0 : Finset (Option (Fin n)) := {none}
    let B := restrictToFlat (A ∘ e) S0 x₀
    have hB : IsSimpleAffine B := hAe.restrictToFlat (by simpa [S0] using hd1) hx₀
    have hdimW : Module.finrank ℝ ↥(⨅ o ∈ S0, LinearMap.ker ((A ∘ e) o).1) = d := by
      have hf := finrank_iInf_ker_of_isSimpleAffine hAe (S := S0) (by simpa [S0] using hd1)
      rw [hf, hd]
      simp [S0]
    let eIdx : Fin n ≃ {o : Option (Fin n) // o ∉ S0} :=
      { toFun := fun i ↦ ⟨some i, by simp [S0]⟩
        invFun := fun o ↦ match o with
          | ⟨some i, _⟩ => i
          | ⟨none, h⟩ => (h (Finset.mem_singleton_self none)).elim
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨o, ho⟩ ↦ by
          cases o with
          | none => exact (ho (Finset.mem_singleton_self none)).elim
          | some _ => rfl }
    have hBe : IsSimpleAffine (B ∘ eIdx) := (isSimpleAffine_comp_equiv B eIdx).mpr hB
    have ih2 := card_faceOfDim_top_fin_of_isSimpleAffine d n
      ↥(⨅ o ∈ S0, LinearMap.ker ((A ∘ e) o).1) hdimW hBe
    rw [card_faceOfDim_equiv B eIdx d] at ih2
    change Fintype.card (FaceOfDim ((A ∘ e) ∘ Option.some) (Module.finrank ℝ V)) +
        Fintype.card (FaceOfDim B (Module.finrank ℝ V - 1)) = _
    rw [hd, Nat.add_sub_cancel, ih1, ih2]
    exact choose_sum_recurrence n (d + 1)

/-- **Zaslavsky–Buck exact chamber count for simple affine arrangements**: every finite simple real
affine hyperplane arrangement `A` of `n = Fintype.card ι` hyperplanes in a `d`-dimensional real
vector space `V` (`d = finrank ℝ V`) partitions `V` into exactly `∑_{k = 0}^d n.choose k`
full-dimensional chambers (`FaceOfDim A d`). -/
theorem card_faceOfDim_top_of_isSimpleAffine [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) :
    Fintype.card (FaceOfDim A (Module.finrank ℝ V)) =
      ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), (Fintype.card ι).choose k := by
  let e := (Fintype.equivFin ι).symm
  rw [← card_faceOfDim_equiv A e (Module.finrank ℝ V)]
  exact card_faceOfDim_top_fin_of_isSimpleAffine (Module.finrank ℝ V) (Fintype.card ι) V rfl
    ((isSimpleAffine_comp_equiv A e).mpr hA)

/-- Product-of-sums cell formula for simple affine arrangements: for `p ≤ finrank ℝ V`, the number
of `p`-dimensional faces of `A` equals `(Fintype.card ι).choose (finrank ℝ V - p)` times the
number of chambers `∑_{j = 0}^p (Fintype.card ι - (finrank ℝ V - p)).choose j` induced on each
`p`-dimensional intersection flat. -/
theorem card_faceOfDim_eq_choose_mul_sum_of_isSimpleAffine [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {p : ℕ}
    (hp : p ≤ Module.finrank ℝ V) :
    Fintype.card (FaceOfDim A p) =
      (Fintype.card ι).choose (Module.finrank ℝ V - p) *
        ∑ j ∈ Finset.range (p + 1),
          (Fintype.card ι - (Module.finrank ℝ V - p)).choose j := by
  classical
  set d := Module.finrank ℝ V
  let P : Finset (Finset ι) := (Finset.univ : Finset ι).powersetCard (d - p)
  have hmaps : ∀ F ∈ (Finset.univ : Finset (FaceOfDim A p)), zeroSet A F.val ∈ P := fun F _ ↦ by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (faceDim_eq_iff_card_zeroSet_eq hA F.val hp).mp F.property⟩
  rw [← Finset.card_univ (α := FaceOfDim A p), Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hperS : ∀ S ∈ P,
      (∑ _ ∈ Finset.univ.filter (fun F : FaceOfDim A p ↦ zeroSet A F.val = S), 1) =
        ∑ j ∈ Finset.range (p + 1), (Fintype.card ι - (d - p)).choose j := by
    intro S hSP
    have hScard : S.card = d - p := (Finset.mem_powersetCard.mp hSP).2
    have hSle : S.card ≤ d := by omega
    obtain ⟨x₀, hx₀⟩ := exists_eval_eq_zero_of_isSimpleAffine hA hSle
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hfib_card : #(Finset.univ.filter (fun F : FaceOfDim A p ↦ zeroSet A F.val = S)) =
        Fintype.card {F : FaceOfDim A p // zeroSet A F.val = S} := by
      rw [Fintype.card_subtype]
    rw [hfib_card, Fintype.card_congr (faceOfDimZeroSetEquiv hA hp hScard hx₀)]
    have hB : IsSimpleAffine (restrictToFlat A S x₀) := hA.restrictToFlat hSle hx₀
    have hdimW : Module.finrank ℝ ↥(⨅ i ∈ S, LinearMap.ker (A i).1) = p := by
      rw [finrank_iInf_ker_of_isSimpleAffine hA hSle, hScard]; omega
    have hidx : Fintype.card {i : ι // i ∉ S} = Fintype.card ι - (d - p) := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]
    rw [← hdimW, card_faceOfDim_top_of_isSimpleAffine hB, hdimW, hidx]
  rw [Finset.sum_congr rfl hperS, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ]

private lemma choose_mul_sum_eq_edelsbrunner_sum (n d : ℕ) {p : ℕ} (hp : p ≤ d) :
    n.choose (d - p) * ∑ j ∈ Finset.range (p + 1), (n - (d - p)).choose j =
      ∑ i ∈ Finset.range (p + 1), (d - i).choose (p - i) * n.choose (d - i) := by
  rw [← Finset.sum_range_reflect (fun j ↦ (n - (d - p)).choose j) (p + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub1 : p + 1 - 1 - i = p - i := by omega
  have hsub2 : (d - i) - (d - p) = p - i := by omega
  have hle : d - p ≤ d - i := by omega
  have hcm := Nat.choose_mul (n := n) hle
  rw [hsub1, ← hsub2, ← hcm, mul_comm (n.choose (d - i)),
    Nat.choose_symm (by omega : d - p ≤ d - i)]

/-- **Edelsbrunner–Zaslavsky `p`-cell enumeration (`card_faceOfDim_of_isSimpleAffine`)**: for any
finite simple real affine hyperplane arrangement `A` of `n = Fintype.card ι` hyperplanes on a
`d`-dimensional real vector space `V` (`d = finrank ℝ V`) and any `0 ≤ p ≤ d`, the number of
`p`-dimensional cells of `A` is
`∑_{i = 0}^p (d - i).choose (p - i) * n.choose (d - i)`. -/
theorem card_faceOfDim_of_isSimpleAffine [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) {p : ℕ}
    (hp : p ≤ Module.finrank ℝ V) :
    Fintype.card (FaceOfDim A p) =
      ∑ i ∈ Finset.range (p + 1),
        (Module.finrank ℝ V - i).choose (p - i) *
          (Fintype.card ι).choose (Module.finrank ℝ V - i) := by
  rw [card_faceOfDim_eq_choose_mul_sum_of_isSimpleAffine hA hp,
    choose_mul_sum_eq_edelsbrunner_sum (Fintype.card ι) (Module.finrank ℝ V) hp]

private lemma sum_edelsbrunner_eq_two_pow_choose_sum (n d : ℕ) :
    ∑ p ∈ Finset.range (d + 1),
        ∑ i ∈ Finset.range (p + 1), (d - i).choose (p - i) * n.choose (d - i) =
      ∑ k ∈ Finset.range (d + 1), 2 ^ k * n.choose k := by
  have hpad : ∀ p ∈ Finset.range (d + 1),
      ∑ i ∈ Finset.range (p + 1), (d - i).choose (p - i) * n.choose (d - i) =
        ∑ i ∈ Finset.range (d + 1),
          if i ≤ p then (d - i).choose (p - i) * n.choose (d - i) else 0 := by
    intro p hp_mem
    have hp : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem)
    let g : ℕ → ℕ := fun i ↦ if i ≤ p then (d - i).choose (p - i) * n.choose (d - i) else 0
    have hsplit : ∑ i ∈ Finset.range (d + 1), g i =
        ∑ i ∈ Finset.range (p + 1), g i + ∑ x ∈ Finset.range (d - p), g (p + 1 + x) := by
      rw [← Finset.sum_range_add g (p + 1) (d - p), show p + 1 + (d - p) = d + 1 by omega]
    have htail : ∑ x ∈ Finset.range (d - p), g (p + 1 + x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hlt : ¬ (p + 1 + x ≤ p) := by omega
        simp [g, hlt]
    rw [hsplit, htail, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hle : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [g, hle]
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (d + 1),
      (∑ p ∈ Finset.range (d + 1),
        if i ≤ p then (d - i).choose (p - i) * n.choose (d - i) else 0) =
        2 ^ (d - i) * n.choose (d - i) := by
    intro i hi_mem
    have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    let h : ℕ → ℕ := fun p ↦ if i ≤ p then (d - i).choose (p - i) * n.choose (d - i) else 0
    have hsplit : ∑ p ∈ Finset.range (d + 1), h p =
        ∑ p ∈ Finset.range i, h p + ∑ r ∈ Finset.range (d - i + 1), h (i + r) := by
      rw [← Finset.sum_range_add h i (d - i + 1), show i + (d - i + 1) = d + 1 by omega]
    have hhead : ∑ p ∈ Finset.range i, h p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hlt : ¬ (i ≤ p) := Nat.not_le.mpr (Finset.mem_range.mp hp)
        simp [h, hlt]
    have htail : ∑ r ∈ Finset.range (d - i + 1), h (i + r) =
        ∑ r ∈ Finset.range (d - i + 1), (d - i).choose r * n.choose (d - i) :=
      Finset.sum_congr rfl fun r _ ↦ by
        simp [h]
    rw [hsplit, hhead, zero_add, htail, ← Finset.sum_mul, Nat.sum_range_choose]
  rw [Finset.sum_congr rfl hinner]
  have href := Finset.sum_range_reflect (fun k ↦ 2 ^ k * n.choose k) (d + 1)
  simpa only [Nat.add_sub_cancel] using href

/-- Total face count of a finite simple real affine hyperplane arrangement `A`: summing the
`p`-cell counts over `0 ≤ p ≤ finrank ℝ V` yields `∑_{k = 0}^d 2^k * n.choose k`, attaining
equality in Buck's total-face upper bound. -/
theorem card_face_of_isSimpleAffine [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsSimpleAffine A) :
    Fintype.card (Face A) =
      ∑ k ∈ Finset.range (Module.finrank ℝ V + 1),
        2 ^ k * (Fintype.card ι).choose k := by
  classical
  have hmaps : ∀ F ∈ (Finset.univ : Finset (Face A)),
      faceDim F.val ∈ Finset.range (Module.finrank ℝ V + 1) :=
    fun F _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (faceDim_le_finrank F.val))
  rw [← Finset.card_univ (α := Face A), Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ p ∈ Finset.range (Module.finrank ℝ V + 1),
      (∑ _ ∈ Finset.univ.filter (fun F : Face A ↦ faceDim F.val = p), 1) =
        ∑ i ∈ Finset.range (p + 1),
          (Module.finrank ℝ V - i).choose (p - i) *
            (Fintype.card ι).choose (Module.finrank ℝ V - i) := by
    intro p hp_mem
    have hp : p ≤ Module.finrank ℝ V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem)
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hcard : #(Finset.univ.filter (fun F : Face A ↦ faceDim F.val = p)) =
        Fintype.card (FaceOfDim A p) := by
      let e : {F : Face A // F ∈ Finset.univ.filter (fun F : Face A ↦ faceDim F.val = p)} ≃
          FaceOfDim A p :=
        { toFun := fun F ↦ ⟨F.val, (Finset.mem_filter.mp F.property).2⟩
          invFun := fun F ↦ ⟨F.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.property⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e]
    rw [hcard, card_faceOfDim_of_isSimpleAffine hA hp]
  rw [Finset.sum_congr rfl hfib,
    sum_edelsbrunner_eq_two_pow_choose_sum (Fintype.card ι) (Module.finrank ℝ V)]

end CellEnumeration

/-! ### Concrete non-vacuity and sharpness witnesses in `ℝ²` -/

section Witnesses

/-- Concrete 3-line simple affine arrangement in `Fin 2 → ℝ` given by `x₀ = 0`, `x₁ = 0`, and
`x₀ + x₁ = 1` (bounding the standard unit right triangle). -/
def triangleLinesAffine : Fin 3 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ
  | 0 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0, 0)
  | 1 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1, 0)
  | 2 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1, 1)

lemma triangleLinesAffine_def :
    triangleLinesAffine = fun i : Fin 3 ↦ match i with
      | 0 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0, 0)
      | 1 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1, 0)
      | 2 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
                LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1, 1) := rfl

@[simp]
lemma eval_triangleLinesAffine_zero (x : Fin 2 → ℝ) :
    eval (triangleLinesAffine 0) x = x 0 := by
  simp [triangleLinesAffine, eval_def]

@[simp]
lemma eval_triangleLinesAffine_one (x : Fin 2 → ℝ) :
    eval (triangleLinesAffine 1) x = x 1 := by
  simp [triangleLinesAffine, eval_def]

@[simp]
lemma eval_triangleLinesAffine_two (x : Fin 2 → ℝ) :
    eval (triangleLinesAffine 2) x = x 0 + x 1 - 1 := by
  simp [triangleLinesAffine, eval_def]

/-- Positive non-vacuity witness: the three lines `x₀ = 0`, `x₁ = 0`, `x₀ + x₁ = 1` in `ℝ²` form
a simple affine hyperplane arrangement. -/
theorem isSimpleAffine_triangleLinesAffine : IsSimpleAffine triangleLinesAffine := by
  rw [isSimpleAffine_iff_unique_inter_of_le (by simp)]
  rw [Module.finrank_fin_fun]
  refine ⟨fun S hS ↦ ?_, fun S hS ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
    · refine ⟨0, by simp, fun y hy ↦ funext fun k ↦ ?_⟩
      have h0 := hy 0 (by simp); have h1 := hy 1 (by simp)
      simp at h0 h1; fin_cases k <;> simp [h0, h1]
    · refine ⟨Pi.single 1 1, by simp, fun y hy ↦ funext fun k ↦ ?_⟩
      have h0 := hy 0 (by simp); have h2 := hy 2 (by simp)
      simp at h0 h2; fin_cases k <;> simp <;> linarith
    · refine ⟨0, by simp, fun y hy ↦ funext fun k ↦ ?_⟩
      have h0 := hy 0 (by simp); have h1 := hy 1 (by simp)
      simp at h0 h1; fin_cases k <;> simp [h0, h1]
    · refine ⟨Pi.single 0 1, by simp, fun y hy ↦ funext fun k ↦ ?_⟩
      have h1 := hy 1 (by simp); have h2 := hy 2 (by simp)
      simp at h1 h2; fin_cases k <;> simp <;> linarith
    · refine ⟨Pi.single 1 1, by simp, fun y hy ↦ funext fun k ↦ ?_⟩
      have h0 := hy 0 (by simp); have h2 := hy 2 (by simp)
      simp at h0 h2; fin_cases k <;> simp <;> linarith
    · refine ⟨Pi.single 0 1, by simp, fun y hy ↦ funext fun k ↦ ?_⟩
      have h1 := hy 1 (by simp); have h2 := hy 2 (by simp)
      simp at h1 h2; fin_cases k <;> simp <;> linarith
  · have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
    subst huniv
    have h0 := hx 0 (Finset.mem_univ 0)
    have h1 := hx 1 (Finset.mem_univ 1)
    have h2 := hx 2 (Finset.mem_univ 2)
    simp at h0 h1 h2
    linarith

/-- The 3-line simple arrangement `triangleLinesAffine` in `ℝ²` has exactly `3` vertices
(`0`-dimensional faces). -/
theorem card_faceOfDim_triangleLinesAffine_zero :
    Fintype.card (FaceOfDim triangleLinesAffine 0) = 3 := by
  rw [card_faceOfDim_of_isSimpleAffine isSimpleAffine_triangleLinesAffine (by simp)]
  simp

/-- The 3-line simple arrangement `triangleLinesAffine` in `ℝ²` has exactly `9` edges/rays
(`1`-dimensional faces). -/
theorem card_faceOfDim_triangleLinesAffine_one :
    Fintype.card (FaceOfDim triangleLinesAffine 1) = 9 := by
  rw [card_faceOfDim_of_isSimpleAffine isSimpleAffine_triangleLinesAffine (by simp)]
  simp [Finset.sum_range_succ]

/-- The 3-line simple arrangement `triangleLinesAffine` in `ℝ²` has exactly `7` chambers
(`2`-dimensional faces). -/
theorem card_faceOfDim_triangleLinesAffine_two :
    Fintype.card (FaceOfDim triangleLinesAffine 2) = 7 := by
  rw [card_faceOfDim_of_isSimpleAffine isSimpleAffine_triangleLinesAffine (by simp)]
  simp [Finset.sum_range_succ]

/-- Concrete 2-parallel-line arrangement in `Fin 2 → ℝ` given by `x₀ = 0` and `x₀ = 1`. -/
def parallelLinesAffine : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ
  | 0 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0, 0)
  | 1 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0, 1)

lemma parallelLinesAffine_def :
    parallelLinesAffine = fun i : Fin 2 ↦ match i with
      | 0 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0, 0)
      | 1 => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0, 1) := rfl

@[simp]
lemma eval_parallelLinesAffine_zero (x : Fin 2 → ℝ) :
    eval (parallelLinesAffine 0) x = x 0 := by
  simp [parallelLinesAffine, eval_def]

@[simp]
lemma eval_parallelLinesAffine_one (x : Fin 2 → ℝ) :
    eval (parallelLinesAffine 1) x = x 0 - 1 := by
  simp [parallelLinesAffine, eval_def]

/-- Negative sharpness witness: two parallel lines `x₀ = 0` and `x₀ = 1` in `ℝ²` fail
`IsSimpleAffine`. -/
theorem not_isSimpleAffine_parallelLinesAffine : ¬ IsSimpleAffine parallelLinesAffine := by
  intro h
  have hli := h.2.1 Finset.univ (by simp)
  have hinj := hli.injective
  have heq : (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin 2))) =
      ⟨1, Finset.mem_univ 1⟩ := hinj rfl
  simp at heq

private lemma faceDim_parallelLinesAffine_eq_two_iff (F : Face parallelLinesAffine) :
    faceDim F.val = 2 ↔ zeroSet parallelLinesAffine F = ∅ := by
  rw [faceDim_eq_finrank_iInf_ker]
  constructor
  · intro hdim
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hle : (⨅ j ∈ zeroSet parallelLinesAffine F,
        LinearMap.ker (parallelLinesAffine j).1) ≤
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) := by
      refine iInf₂_le_of_le i hi ?_
      fin_cases i <;> rfl
    have htop : LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 := Submodule.finrank_mono hle
      have h2 := Submodule.finrank_le
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))
      rw [hdim] at h1
      rw [Module.finrank_fin_fun] at h2 ⊢
      omega
    have hmem : (Pi.single 0 1 : Fin 2 → ℝ) ∈
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) :=
      htop ▸ Submodule.mem_top
    simp at hmem
  · intro hemp
    have htop : (⨅ j ∈ (∅ : Finset (Fin 2)), LinearMap.ker (parallelLinesAffine j).1) = ⊤ := by
      simp
    rw [hemp, htop, finrank_top, Module.finrank_fin_fun]

/-- Sharpness witness: the two parallel lines `x₀ = 0` and `x₀ = 1` in `ℝ²` determine exactly `3`
full-dimensional chambers (`x₀ < 0`, `0 < x₀ < 1`, `1 < x₀`), strictly fewer than the simple-case
formula `∑_{k = 0}^2 2.choose k = 4`. -/
theorem card_faceOfDim_parallelLinesAffine_two :
    Fintype.card (FaceOfDim parallelLinesAffine 2) = 3 := by
  let pt : Fin 3 → (Fin 2 → ℝ) := fun k ↦
    if k = 0 then Pi.single 0 (-1)
    else if k = 1 then Pi.single 0 (2⁻¹ : ℝ)
    else Pi.single 0 2
  have hs00 : signVector parallelLinesAffine (pt 0) 0 = -1 := by
    rw [signVector_apply, eval_parallelLinesAffine_zero]
    exact sign_neg (by simp [pt])
  have hs01 : signVector parallelLinesAffine (pt 0) 1 = -1 := by
    rw [signVector_apply, eval_parallelLinesAffine_one]
    exact sign_neg (by dsimp only [pt]; norm_num)
  have hs10 : signVector parallelLinesAffine (pt 1) 0 = 1 := by
    rw [signVector_apply, eval_parallelLinesAffine_zero]
    exact sign_pos (by simp [pt])
  have hs11 : signVector parallelLinesAffine (pt 1) 1 = -1 := by
    rw [signVector_apply, eval_parallelLinesAffine_one]
    exact sign_neg (by dsimp only [pt]; norm_num)
  have hs20 : signVector parallelLinesAffine (pt 2) 0 = 1 := by
    rw [signVector_apply, eval_parallelLinesAffine_zero]
    exact sign_pos (by simp [pt])
  have hs21 : signVector parallelLinesAffine (pt 2) 1 = 1 := by
    rw [signVector_apply, eval_parallelLinesAffine_one]
    exact sign_pos (by dsimp only [pt]; norm_num)
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hdim_pt : ∀ k : Fin 3, faceDim (faceAt parallelLinesAffine (pt k)).val = 2 := fun k ↦ by
    rw [faceDim_parallelLinesAffine_eq_two_iff, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_zeroSet_iff, signOfFace_faceAt] at hi
    rcases hfin3 k with rfl | rfl | rfl <;> rcases hfin2 i with rfl | rfl
    · rw [hs00] at hi; simp at hi
    · rw [hs01] at hi; simp at hi
    · rw [hs10] at hi; simp at hi
    · rw [hs11] at hi; simp at hi
    · rw [hs20] at hi; simp at hi
    · rw [hs21] at hi; simp at hi
  let φ : Fin 3 → FaceOfDim parallelLinesAffine 2 := fun k ↦
    ⟨faceAt parallelLinesAffine (pt k), hdim_pt k⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hEq ↦ ?_, fun F ↦ ?_⟩
    · have hs := (faceAt_eq_iff _ _ _).mp (congrArg Subtype.val hEq)
      have h0 := congrFun hs 0
      have h1 := congrFun hs 1
      rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl
      · rfl
      · rw [hs00, hs10] at h0; exact absurd h0 (by decide)
      · rw [hs00, hs20] at h0; exact absurd h0 (by decide)
      · rw [hs10, hs00] at h0; exact absurd h0 (by decide)
      · rfl
      · rw [hs11, hs21] at h1; exact absurd h1 (by decide)
      · rw [hs20, hs00] at h0; exact absurd h0 (by decide)
      · rw [hs21, hs11] at h1; exact absurd h1 (by decide)
      · rfl
    · obtain ⟨x, hxF⟩ := F.val.property.1
      have hemp := (faceDim_parallelLinesAffine_eq_two_iff F.val).mp F.property
      have hnz : ∀ i : Fin 2, eval (parallelLinesAffine i) x ≠ 0 := fun i h0 ↦ by
        have hm : i ∈ zeroSet parallelLinesAffine F.val :=
          (mem_zeroSet_iff_of_mem hxF i).mpr h0
        rw [hemp] at hm
        exact Finset.notMem_empty _ hm
      have hx0 : x 0 ≠ 0 := by simpa using hnz 0
      have hx1 : x 0 - 1 ≠ 0 := by simpa using hnz 1
      rcases lt_or_gt_of_ne hx0 with hlt0 | hgt0
      · refine ⟨0, FaceOfDim.ext ?_⟩
        dsimp only [φ]
        rw [← faceAt_eq_of_mem hxF, faceAt_eq_iff]; funext i
        rcases hfin2 i with rfl | rfl
        · rw [hs00, signVector_apply, eval_parallelLinesAffine_zero, sign_neg hlt0]
        · rw [hs01, signVector_apply, eval_parallelLinesAffine_one,
            sign_neg (by linarith : x 0 - 1 < 0)]
      · rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
        · refine ⟨1, FaceOfDim.ext ?_⟩
          dsimp only [φ]
          rw [← faceAt_eq_of_mem hxF, faceAt_eq_iff]; funext i
          rcases hfin2 i with rfl | rfl
          · rw [hs10, signVector_apply, eval_parallelLinesAffine_zero, sign_pos hgt0]
          · rw [hs11, signVector_apply, eval_parallelLinesAffine_one, sign_neg hlt1]
        · refine ⟨2, FaceOfDim.ext ?_⟩
          dsimp only [φ]
          rw [← faceAt_eq_of_mem hxF, faceAt_eq_iff]; funext i
          rcases hfin2 i with rfl | rfl
          · rw [hs20, signVector_apply, eval_parallelLinesAffine_zero, sign_pos hgt0]
          · rw [hs21, signVector_apply, eval_parallelLinesAffine_one, sign_pos hgt1]
  exact (Fintype.card_of_bijective hbij).symm.trans (Fintype.card_fin 3)

/-- The `2`-face count of `parallelLinesAffine` strictly disagrees with Edelsbrunner's simple-case
formula (`3 ≠ 4`), confirming that `IsSimpleAffine` cannot be omitted in
`card_faceOfDim_of_isSimpleAffine`. -/
theorem card_faceOfDim_parallelLinesAffine_two_ne :
    Fintype.card (FaceOfDim parallelLinesAffine 2) ≠
      ∑ i ∈ Finset.range (2 + 1),
        (Module.finrank ℝ (Fin 2 → ℝ) - i).choose (2 - i) *
          (Fintype.card (Fin 2)).choose (Module.finrank ℝ (Fin 2 → ℝ) - i) := by
  rw [card_faceOfDim_parallelLinesAffine_two]
  simp [Finset.sum_range_succ]

end Witnesses

end HyperplaneArrangement

end
