module

public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial
public import PaperLib.Geometry.HyperplaneArrangement.Face
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Zuev's Lower Bound, Topological Regions, and Resilient Subsets

Combinatorial and topological lower bounds on the number of regions of real hyperplane
arrangements, following Yu. Zuev (1991):

1. **Zuev's region lower bound**: For every finite real affine hyperplane arrangement `A` on a
   finite-dimensional real vector space `V` (without general-position, simplicity, or
   non-degeneracy assumptions), `Fintype.card (AffineFlat A) ≤ Fintype.card (FaceOfDim A D)`
   where `D = Module.finrank ℝ V`.
2. **Topological regions**: Under `∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0` (in particular for
   `IsNonzeroAffine A`), full-dimensional faces `FaceOfDim A D` are open, convex, connected, and
   partition the arrangement complement `{v : V | ∀ i, eval (A i) v ≠ 0}`, giving a canonical
   bijection `faceOfDimEquivConnectedComponents` and the topological lower bound
   `card_affineFlat_le_connectedComponents`.
3. **Resilience and central inner-product arrangements**: Definition of `IsResilient` for vector
   families and `centralInnerArrangement` in an inner-product space, the canonical injection
   `flatOfResilientInj` sending a resilient subset `I` to `(Submodule.span ℝ (x '' I))ᗮ`, and the
   chain of bounds `|resilient| ≤ |AffineFlat| ≤ |FaceOfDim| ≤ |ConnectedComponents|`.
4. **Concrete witnesses**: Exact equality `4 ≤ 4` for the standard orthonormal basis of
   `EuclideanSpace ℝ (Fin 2)` (`zuev_witness_fin_two_ortho`), and `[e₀, e₁, e₀ + e₁]`
   exhibiting failure of subset-heredity for `IsResilient` (`{0, 1} ⊆ {0, 1, 2}`) together with
   `5` flats vs `6` regions (`not_isResilient_subset_fin_two`).

## Main declarations

- `HyperplaneArrangement.card_affineFlat_le_faceOfDim`: Zuev's lower bound for arbitrary finite
  real affine hyperplane arrangements.
- `HyperplaneArrangement.complement_iUnion_affineHyperplaneSet_eq`,
  `HyperplaneArrangement.isOpen_faceOfDim`, `HyperplaneArrangement.isConnected_faceOfDim`,
  `HyperplaneArrangement.faceOfDim_subset_complement`,
  `HyperplaneArrangement.faceOfDimEquivConnectedComponents`,
  `HyperplaneArrangement.finite_connectedComponents_complement`,
  `HyperplaneArrangement.natCard_affineFlat_le_connectedComponents`,
  `HyperplaneArrangement.card_affineFlat_le_connectedComponents`: topological region bijection and
  lower bounds (plus `IsNonzeroAffine` corollaries).
- `HyperplaneArrangement.IsResilient`, `HyperplaneArrangement.centralInnerArrangement`,
  `HyperplaneArrangement.flatOfResilientInj`, `HyperplaneArrangement.card_resilient_le_affineFlat`,
  `HyperplaneArrangement.card_resilient_le_faceOfDim`,
  `HyperplaneArrangement.natCard_resilient_le_connectedComponents`,
  `HyperplaneArrangement.card_resilient_le_connectedComponents`: resilience theory and bounds.
- `HyperplaneArrangement.zuev_witness_fin_two_ortho`,
  `HyperplaneArrangement.not_isResilient_subset_fin_two`: concrete sharpness and counterexample
  witnesses in `EuclideanSpace ℝ (Fin 2)`.

## References

* Roman Vershynin, *Are most Boolean functions determined by low frequencies?*, arXiv:2401.13143
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset InnerProductSpace

namespace HyperplaneArrangement

/-! ### Part 1: Zuev's lower bound for real affine hyperplane arrangements -/

section ZuevHelpers

variable {ι ι' V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma sign_add_eq_of_abs_lt' {a b : ℝ} (ha : a ≠ 0) (hab : |b| < |a|) :
    SignType.sign (a + b) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at hab; rw [sign_neg h, sign_neg (by linarith [(abs_lt.mp hab).2])]
  · rw [abs_of_pos h] at hab; rw [sign_pos h, sign_pos (by linarith [(abs_lt.mp hab).1])]

private lemma finrank_ker_eq_pred [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ V := by
  obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  have htop : LinearMap.range f = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [htop, finrank_top, Module.finrank_self] at hrn; omega

private lemma vectorSpan_faceAt_eq_top_of_ker [Finite ι]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) (hzero : ∀ i, eval (A i) x = 0 → (A i).1 = 0) :
    vectorSpan ℝ (faceAt A x).val = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  rw [eq_top_iff]
  intro w _
  let rad : ι → ℝ := fun i ↦
    if eval (A i) x = 0 then 1 else |eval (A i) x| / (2 * (|(A i).1 w| + 1))
  let S : Finset ℝ := insert 1 (Finset.univ.image rad)
  let t : ℝ := S.min' (Finset.insert_nonempty 1 _)
  have ht_pos : 0 < t := by
    rw [Finset.lt_min'_iff]
    rintro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'
      dsimp only [rad]
      split_ifs with h0
      · exact zero_lt_one
      · positivity
  have hmem : x + t • w ∈ (faceAt A x).val := by
    rw [coe_faceAt, mem_faceOfPoint_iff]; funext i
    rw [signVector_apply, signVector_apply, eval_add_smul]
    by_cases h0 : eval (A i) x = 0
    · rw [hzero i h0]; simp [h0]
    · have hle : t ≤ |eval (A i) x| / (2 * (|(A i).1 w| + 1)) := by
        have hm := Finset.min'_le S (rad i)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ i)))
        simpa [t, rad, h0] using hm
      have hden : 0 < 2 * (|(A i).1 w| + 1) := by positivity
      have hbd : t * (2 * (|(A i).1 w| + 1)) ≤ |eval (A i) x| := (le_div_iff₀ hden).mp hle
      have hlt : |t * (A i).1 w| < |eval (A i) x| := by
        rw [abs_mul, abs_of_pos ht_pos]
        have habs : 0 < |eval (A i) x| := abs_pos.mpr h0
        nlinarith
      exact sign_add_eq_of_abs_lt' h0 hlt
  have htv : t • w ∈ vectorSpan ℝ (faceAt A x).val := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hmem (self_mem_faceOfPoint A x)
  have hsm := (vectorSpan ℝ (faceAt A x).val).smul_mem t⁻¹ htv
  rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsm

private lemma vectorSpan_inter_sign_ne_zero [Finite ι] (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {G : Face (A ∘ Option.some)} {x : V} (hxG : x ∈ G.val) (hx : eval (A none) x ≠ 0) :
    vectorSpan ℝ (faceAt A x).val = vectorSpan ℝ G.val := by
  have hsub : (faceAt A x).val ⊆ G.val := by
    rw [← coarsenFace_eq_iff_subset A Option.some, coarsenFace_faceAt]; exact faceAt_eq_of_mem hxG
  refine le_antisymm (vectorSpan_mono ℝ hsub) fun v hv ↦ ?_
  obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G hxG hv
  let t : ℝ := min (ε / 2) (|eval (A none) x| / (2 * (|(A none).1 v| + 1)))
  have habs_pos : 0 < |eval (A none) x| := abs_pos.mpr hx
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have hxtG : x + t • v ∈ G.val :=
    hmem t (by rw [abs_of_pos ht_pos]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have htv_lt : |t * (A none).1 v| < |eval (A none) x| := by
    have hbd : t * (2 * (|(A none).1 v| + 1)) ≤ |eval (A none) x| :=
      (le_div_iff₀ (by positivity : 0 < 2 * (|(A none).1 v| + 1))).mp (min_le_right _ _)
    rw [abs_mul, abs_of_pos ht_pos]; nlinarith
  have hxtF : x + t • v ∈ (faceAt A x).val := by
    rw [coe_faceAt, mem_faceOfPoint_iff]; funext o; cases o with
    | none =>
      rw [signVector_apply, signVector_apply, eval_add_smul]; exact sign_add_eq_of_abs_lt' hx htv_lt
    | some i =>
      exact congrFun ((signOfFace_eq_signVector hxtG).symm.trans (signOfFace_eq_signVector hxG)) i
  have htv : t • v ∈ vectorSpan ℝ (faceAt A x).val := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxtF (self_mem_faceOfPoint A x)
  have hsm := (vectorSpan ℝ (faceAt A x).val).smul_mem t⁻¹ htv
  rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsm

private def restrictKer (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) (x₀ : V) :
    ι → (LinearMap.ker (A none).1 →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ ((A (some i)).1.comp (LinearMap.ker (A none).1).subtype, -eval (A (some i)) x₀)

private lemma eval_restrictKer (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (x₀ : V) (i : ι) (v : LinearMap.ker (A none).1) :
    eval (restrictKer A x₀ i) v = eval (A (some i)) (x₀ + v.val) := by
  simp only [restrictKer, eval_def, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
  ring

private lemma signVector_restrictKer (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (x₀ : V) (v : LinearMap.ker (A none).1) :
    signVector (restrictKer A x₀) v = fun i ↦ signVector A (x₀ + v.val) (some i) := by
  funext i; simp only [signVector_apply, eval_restrictKer]

private lemma card_affineFlat_equiv [Fintype ι] [Fintype ι']
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (e : ι' ≃ ι) :
    Fintype.card (AffineFlat (A ∘ e)) = Fintype.card (AffineFlat A) := by
  classical
  have hmem : ∀ X : Set V, X ∈ affineFlatFinset (A ∘ e) ↔ X ∈ affineFlatFinset A := fun X ↦ by
    simp only [mem_affineFlatFinset_iff, Function.comp_apply]
    refine and_congr_right fun _ ↦ ⟨fun ⟨S', hS', hSX⟩ ↦ ?_, fun ⟨S, hS, hSX⟩ ↦ ?_⟩
    · refine ⟨S'.image e, fun i hi ↦ ?_, ?_⟩
      · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi; exact hS' i' hi'
      · rw [← hSX]; ext v; simp only [Set.mem_iInter, Finset.mem_image]
        exact ⟨fun h i' hi' ↦ h (e i') ⟨i', hi', rfl⟩,
          fun h i ⟨i', hi', hiEq⟩ ↦ hiEq ▸ h i' hi'⟩
    · refine ⟨S.image e.symm, fun i' hi' ↦ ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'; simpa using hS i hi
      · rw [← hSX]; ext v; simp only [Set.mem_iInter, Finset.mem_image]
        exact ⟨fun h i hi ↦ by simpa using h (e.symm i) ⟨i, hi, rfl⟩,
          fun h i' ⟨i, hi, hiEq⟩ ↦ by simpa [← hiEq] using h i hi⟩
  exact Fintype.card_congr
    { toFun := fun X ↦ ⟨X.val, (hmem (OrderDual.ofDual X.val)).mp X.property⟩
      invFun := fun X ↦ ⟨X.val, (hmem (OrderDual.ofDual X.val)).mpr X.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_faceOfDim_equiv [Finite ι] [Finite ι']
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (e : ι' ≃ ι) (k : ℕ) :
    Fintype.card (FaceOfDim (A ∘ e) k) = Fintype.card (FaceOfDim A k) := by
  classical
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

private lemma coarsenFace_faceOfDim_surjective [Finite ι] [FiniteDimensional ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι) :
    Function.Surjective (fun F : FaceOfDim A (Module.finrank ℝ V) ↦
      (⟨coarsenFace A f F.val, le_antisymm (faceDim_le_finrank _)
        (F.property.symm.trans_le (faceDim_mono (subset_coarsenFace A f F.val)))⟩ :
          FaceOfDim (A ∘ f) (Module.finrank ℝ V))) := by
  intro G
  obtain ⟨F, hFG, hdim⟩ := exists_subface_faceDim_eq A f G.val
  refine ⟨⟨F, hdim.trans G.property⟩, FaceOfDim.ext ?_⟩
  exact (coarsenFace_eq_iff_subset A f F G.val).mpr hFG

private lemma affineHyperplaneSet_eq_of_ker_le [FiniteDimensional ℝ V]
    {h₁ h₂ : (V →ₗ[ℝ] ℝ) × ℝ} (hh₁ : h₁.1 ≠ 0) (hh₂ : h₂.1 ≠ 0)
    (hker : LinearMap.ker h₁.1 ≤ LinearMap.ker h₂.1) {v₀ : V}
    (hv₁ : v₀ ∈ affineHyperplaneSet h₁) (hv₂ : v₀ ∈ affineHyperplaneSet h₂) :
    affineHyperplaneSet h₂ = affineHyperplaneSet h₁ := by
  have hdim : Module.finrank ℝ (LinearMap.ker h₁.1) = Module.finrank ℝ (LinearMap.ker h₂.1) := by
    have h1 := finrank_ker_eq_pred hh₁
    have h2 := finrank_ker_eq_pred hh₂
    omega
  have hkeq : LinearMap.ker h₁.1 = LinearMap.ker h₂.1 :=
    Submodule.eq_of_le_of_finrank_eq hker hdim
  ext v
  rw [mem_affineHyperplaneSet_iff, mem_affineHyperplaneSet_iff]
  have h1 : h₁.1 v = h₁.2 ↔ v - v₀ ∈ LinearMap.ker h₁.1 := by
    rw [LinearMap.mem_ker, map_sub, mem_affineHyperplaneSet_iff.mp hv₁, sub_eq_zero]
  have h2 : h₂.1 v = h₂.2 ↔ v - v₀ ∈ LinearMap.ker h₂.1 := by
    rw [LinearMap.mem_ker, map_sub, mem_affineHyperplaneSet_iff.mp hv₂, sub_eq_zero]
  rw [h1, h2, hkeq]

private lemma card_affineFlat_option_le_degenerate [Fintype ι]
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hdeg : (A none).1 = 0 ∨ affineHyperplaneSet (A none) = ∅ ∨
      ∃ i : ι, (A (some i)).1 ≠ 0 ∧
        affineHyperplaneSet (A (some i)) = affineHyperplaneSet (A none)) :
    Fintype.card (AffineFlat A) ≤ Fintype.card (AffineFlat (A ∘ Option.some)) := by
  classical
  have hmem : ∀ X : AffineFlat A, X.set ∈ affineFlatFinset (A ∘ Option.some) := by
    intro X
    obtain ⟨hne, S, hS, hSX⟩ := mem_affineFlatFinset_iff.mp X.property
    rw [mem_affineFlatFinset_iff]
    refine ⟨hne, ?_⟩
    by_cases hnone : none ∈ S
    · rcases hdeg with h0 | hempty | ⟨i, hi, heq⟩
      · exact (hS none hnone h0).elim
      · exfalso
        obtain ⟨v₀, hv₀⟩ := hne
        have hv₀' := Set.mem_iInter₂.mp (hSX.symm ▸ hv₀) none hnone
        rw [hempty] at hv₀'
        exact hv₀'
      · refine ⟨insert i (S.preimage Option.some (Option.some_injective _).injOn), ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact hi
          · exact hS (some j) (Finset.mem_preimage.mp hj')
        · rw [AffineFlat.set_def, ← hSX]; ext v
          simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_preimage, Function.comp_apply]
          constructor
          · intro hv o ho
            cases o with
            | none => rw [← heq]; exact hv i (Or.inl rfl)
            | some j => exact hv j (Or.inr ho)
          · intro hv j hj
            rcases hj with rfl | hj'
            · rw [heq]; exact hv none hnone
            · exact hv (some j) hj'
    · refine ⟨S.preimage Option.some (Option.some_injective _).injOn, ?_, ?_⟩
      · intro j hj; exact hS (some j) (Finset.mem_preimage.mp hj)
      · rw [AffineFlat.set_def, ← hSX]; ext v
        simp only [Set.mem_iInter, Finset.mem_preimage, Function.comp_apply]
        refine ⟨fun hv o ho ↦ ?_, fun hv j hj ↦ hv (some j) hj⟩
        cases o with
        | none => exact (hnone ho).elim
        | some j => exact hv j ho
  refine Fintype.card_le_of_injective
    (fun X : AffineFlat A ↦ (⟨X.val, hmem X⟩ : AffineFlat (A ∘ Option.some))) ?_
  intro X Y hEq
  exact AffineFlat.ext (congrArg (AffineFlat.set (A := A ∘ Option.some)) hEq)

private lemma card_affineFlat_option_le_cutting [Fintype ι] [FiniteDimensional ℝ V]
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hlin : (A none).1 ≠ 0) {x₀ : V} (hx₀ : eval (A none) x₀ = 0)
    (huniq : ∀ i : ι, (A (some i)).1 ≠ 0 →
      affineHyperplaneSet (A (some i)) ≠ affineHyperplaneSet (A none)) :
    Fintype.card (AffineFlat A) ≤
      Fintype.card (AffineFlat (A ∘ Option.some)) +
        Fintype.card (AffineFlat (restrictKer A x₀)) := by
  classical
  let K := LinearMap.ker (A none).1
  have hx₀' : (A none).1 x₀ = (A none).2 := by rwa [eval_def, sub_eq_zero] at hx₀
  have hpart : Fintype.card (AffineFlat A) =
      Fintype.card {X : AffineFlat A // X.set ∈ affineFlatFinset (A ∘ Option.some)} +
      Fintype.card {X : AffineFlat A // X.set ∉ affineFlatFinset (A ∘ Option.some)} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr
      (Equiv.sumCompl (fun X : AffineFlat A ↦ X.set ∈ affineFlatFinset (A ∘ Option.some))).symm
  have h1 : Fintype.card {X : AffineFlat A // X.set ∈ affineFlatFinset (A ∘ Option.some)} ≤
      Fintype.card (AffineFlat (A ∘ Option.some)) :=
    Fintype.card_le_of_injective
      (fun X ↦ (⟨X.val.val, X.property⟩ : AffineFlat (A ∘ Option.some)))
      fun X Y hEq ↦ Subtype.ext (AffineFlat.ext
        (congrArg (AffineFlat.set (A := A ∘ Option.some)) hEq))
  have hsub_hyp : ∀ X : AffineFlat A, X.set ∉ affineFlatFinset (A ∘ Option.some) →
      X.set ⊆ affineHyperplaneSet (A none) ∧
        {v : K | x₀ + v.val ∈ X.set} ∈ affineFlatFinset (restrictKer A x₀) := by
    intro X hnot
    obtain ⟨⟨y₀, hy₀'⟩, S, hS, hSX'⟩ := mem_affineFlatFinset_iff.mp X.property
    have hy₀ : y₀ ∈ X.set := hy₀'
    have hSX : (⋂ i ∈ S, affineHyperplaneSet (A i)) = X.set := hSX'
    have hnone : none ∈ S := by
      by_contra hno
      apply hnot
      rw [mem_affineFlatFinset_iff]
      refine ⟨⟨y₀, hy₀⟩, S.preimage Option.some (Option.some_injective _).injOn, ?_, ?_⟩
      · intro j hj; exact hS (some j) (Finset.mem_preimage.mp hj)
      · rw [← hSX]; ext v
        simp only [Set.mem_iInter, Finset.mem_preimage, Function.comp_apply]
        refine ⟨fun hv o ho ↦ ?_, fun hv j hj ↦ hv (some j) hj⟩
        cases o with
        | none => exact (hno ho).elim
        | some j => exact hv j ho
    have hXsub : X.set ⊆ affineHyperplaneSet (A none) := fun v hv ↦ by
      rw [← hSX] at hv
      exact Set.mem_iInter₂.mp hv none hnone
    have hy₀_hyp : y₀ ∈ affineHyperplaneSet (A none) := hXsub hy₀
    have hy₀K : y₀ - x₀ ∈ K := by
      rw [LinearMap.mem_ker, map_sub, mem_affineHyperplaneSet_iff.mp hy₀_hyp, hx₀', sub_self]
    have hneK : {v : K | x₀ + v.val ∈ X.set}.Nonempty :=
      ⟨⟨y₀ - x₀, hy₀K⟩, by simpa [add_sub_cancel] using hy₀⟩
    let T : Finset ι := S.preimage Option.some (Option.some_injective _).injOn
    have hT_ne : ∀ i ∈ T, (restrictKer A x₀ i).1 ≠ 0 := by
      intro i hi h0
      have hiS : some i ∈ S := Finset.mem_preimage.mp hi
      have hker_le : K ≤ LinearMap.ker (A (some i)).1 := fun w hw ↦ by
        have := LinearMap.congr_fun h0 ⟨w, hw⟩
        simpa [restrictKer] using this
      have hy₀_i : y₀ ∈ affineHyperplaneSet (A (some i)) := by
        rw [← hSX] at hy₀
        exact Set.mem_iInter₂.mp hy₀ (some i) hiS
      exact huniq i (hS (some i) hiS)
        (affineHyperplaneSet_eq_of_ker_le hlin (hS (some i) hiS) hker_le hy₀_hyp hy₀_i)
    refine ⟨hXsub, mem_affineFlatFinset_iff.mpr ⟨hneK, T, hT_ne, ?_⟩⟩
    ext v
    rw [Set.mem_iInter₂, Set.mem_ofPred_eq, ← hSX, Set.mem_iInter₂]
    constructor
    · intro hv o ho
      cases o with
      | none =>
        rw [mem_affineHyperplaneSet_iff, map_add, LinearMap.mem_ker.mp v.property, add_zero]
        exact hx₀'
      | some i =>
        have hvi := mem_affineHyperplaneSet_iff.mp (hv i (Finset.mem_preimage.mpr ho))
        rw [mem_affineHyperplaneSet_iff]
        have hev := eval_restrictKer A x₀ i v
        simp only [eval_def] at hev hvi ⊢
        linarith
    · intro hv i hi
      have hvi := mem_affineHyperplaneSet_iff.mp (hv (some i) (Finset.mem_preimage.mp hi))
      rw [mem_affineHyperplaneSet_iff]
      have hev := eval_restrictKer A x₀ i v
      simp only [eval_def] at hev hvi ⊢
      linarith
  have h2 : Fintype.card {X : AffineFlat A // X.set ∉ affineFlatFinset (A ∘ Option.some)} ≤
      Fintype.card (AffineFlat (restrictKer A x₀)) := by
    refine Fintype.card_le_of_injective
      (fun X ↦ (⟨OrderDual.toDual {v : K | x₀ + v.val ∈ X.val.set},
        (hsub_hyp X.val X.property).2⟩ : AffineFlat (restrictKer A x₀))) ?_
    intro X Y hEq
    have hset : {v : K | x₀ + v.val ∈ X.val.set} = {v : K | x₀ + v.val ∈ Y.val.set} :=
      congrArg AffineFlat.set hEq
    have himg : ∀ Z : AffineFlat A, Z.set ∉ affineFlatFinset (A ∘ Option.some) →
        (fun v : K ↦ x₀ + v.val) '' {v : K | x₀ + v.val ∈ Z.set} = Z.set := fun Z hZ ↦ by
      ext y; refine ⟨fun ⟨v, hv, hvy⟩ ↦ hvy ▸ hv, fun hy ↦ ?_⟩
      have hy_hyp : y ∈ affineHyperplaneSet (A none) := (hsub_hyp Z hZ).1 hy
      have hyK : y - x₀ ∈ K := by
        rw [LinearMap.mem_ker, map_sub, mem_affineHyperplaneSet_iff.mp hy_hyp, hx₀', sub_self]
      exact ⟨⟨y - x₀, hyK⟩, by simpa [add_sub_cancel] using hy, by simp⟩
    apply Subtype.ext; apply AffineFlat.ext
    rw [← himg X.val X.property, ← himg Y.val Y.property, hset]
  omega

private lemma card_faceOfDim_option_ge_cutting [Finite ι] [FiniteDimensional ℝ V]
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hlin : (A none).1 ≠ 0) {x₀ : V} (hx₀ : eval (A none) x₀ = 0)
    (huniq : ∀ i : ι, (A (some i)).1 ≠ 0 →
      affineHyperplaneSet (A (some i)) ≠ affineHyperplaneSet (A none)) :
    Fintype.card (FaceOfDim (A ∘ Option.some) (Module.finrank ℝ V)) +
        Fintype.card (FaceOfDim (restrictKer A x₀) (Module.finrank ℝ (LinearMap.ker (A none).1))) ≤
      Fintype.card (FaceOfDim A (Module.finrank ℝ V)) := by
  classical
  set D := Module.finrank ℝ V
  let K := LinearMap.ker (A none).1
  let A' := A ∘ Option.some
  let A'' := restrictKer A x₀
  let splitG : Finset (FaceOfDim A' D) :=
    Finset.univ.filter fun G ↦
      (∃ x ∈ G.val.val, eval (A none) x = 0) ∧ (∃ y ∈ G.val.val, eval (A none) y ≠ 0)
  let g : FaceOfDim A D → FaceOfDim A' D := fun F ↦
    ⟨coarsenFace A Option.some F.val, le_antisymm (faceDim_le_finrank _)
      (F.property.symm.trans_le (faceDim_mono (subset_coarsenFace A Option.some F.val)))⟩
  have hfib_sum : Fintype.card (FaceOfDim A D) =
      ∑ G : FaceOfDim A' D, #{F : FaceOfDim A D | coarsenFace A Option.some F.val = G.val} := by
    rw [← Finset.card_univ (α := FaceOfDim A D), Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ FaceOfDim.ext h⟩
  have hperG : ∀ G : FaceOfDim A' D,
      (1 + if G ∈ splitG then 1 else 0) ≤
        #{F : FaceOfDim A D | coarsenFace A Option.some F.val = G.val} := by
    intro G
    by_cases hG : G ∈ splitG
    · simp only [hG, ↓reduceIte]
      obtain ⟨⟨z₀, hz₀G, hz₀⟩, ⟨y, hyG, hy⟩⟩ := (Finset.mem_filter.mp hG).2
      have hvG : y - z₀ ∈ vectorSpan ℝ G.val.val := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyG hz₀G
      have hfv : (A none).1 (y - z₀) ≠ 0 := by rw [← eval_sub_eq, hz₀, sub_zero]; exact hy
      obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G.val hz₀G hvG
      have h1G := hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
      have h2G := hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
      obtain ⟨xp, hxpG, hxp, xm, hxmG, hxm⟩ :
          ∃ xp ∈ G.val.val, 0 < eval (A none) xp ∧ ∃ xm ∈ G.val.val, eval (A none) xm < 0 := by
        rcases lt_or_gt_of_ne hfv with _ | _
        · exact ⟨_, h2G, by rw [eval_add_smul, hz₀, zero_add]; nlinarith,
                 _, h1G, by rw [eval_add_smul, hz₀, zero_add]; nlinarith⟩
        · exact ⟨_, h1G, by rw [eval_add_smul, hz₀, zero_add]; nlinarith,
                 _, h2G, by rw [eval_add_smul, hz₀, zero_add]; nlinarith⟩
      let Fp : FaceOfDim A D := ⟨faceAt A xp, by
        rw [faceDim_def, vectorSpan_inter_sign_ne_zero A hxpG hxp.ne']; exact G.property⟩
      let Fm : FaceOfDim A D := ⟨faceAt A xm, by
        rw [faceDim_def, vectorSpan_inter_sign_ne_zero A hxmG hxm.ne]; exact G.property⟩
      have hne : Fp ≠ Fm := fun h ↦ by
        have h1 : signVector A xp none = signVector A xm none :=
          congrFun ((faceAt_eq_iff A xp xm).mp (congrArg Subtype.val h)) none
        simp [signVector_apply, sign_pos hxp, sign_neg hxm] at h1
      have hsub : ({Fp, Fm} : Finset (FaceOfDim A D)) ⊆
          Finset.univ.filter fun F : FaceOfDim A D ↦ coarsenFace A Option.some F.val = G.val := by
        intro F hF
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_insert.mp hF with rfl | hFm
        · rw [show Fp.val = faceAt A xp from rfl, coarsenFace_faceAt]
          exact faceAt_eq_of_mem hxpG
        · rw [Finset.mem_singleton.mp hFm, show Fm.val = faceAt A xm from rfl, coarsenFace_faceAt]
          exact faceAt_eq_of_mem hxmG
      calc 1 + 1 = ({Fp, Fm} : Finset (FaceOfDim A D)).card := (Finset.card_pair hne).symm
        _ ≤ #{F : FaceOfDim A D | coarsenFace A Option.some F.val = G.val} :=
            Finset.card_le_card hsub
    · simp only [hG, ↓reduceIte, add_zero]
      obtain ⟨F, hF⟩ := coarsenFace_faceOfDim_surjective A Option.some G
      exact Finset.card_pos.mpr
        ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ F, congrArg Subtype.val hF⟩⟩
  have hsum_ge :
      Fintype.card (FaceOfDim A' D) + splitG.card ≤ Fintype.card (FaceOfDim A D) := by
    rw [hfib_sum]
    calc Fintype.card (FaceOfDim A' D) + splitG.card
      _ = ∑ G : FaceOfDim A' D, (1 + if G ∈ splitG then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_univ, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
            mul_one]
      _ ≤ ∑ G : FaceOfDim A' D, #{F : FaceOfDim A D | coarsenFace A Option.some F.val = G.val} :=
          Finset.sum_le_sum fun G _ ↦ hperG G
  have hR_zero : ∀ (R : FaceOfDim A'' (Module.finrank ℝ K)) (v : K) (hv : v ∈ R.val.val) (i : ι),
      eval (A' i) (x₀ + v.val) = 0 → (A' i).1 = 0 := by
    intro R v hv i hev0
    by_contra hi0
    have hev'' : eval (A'' i) v = 0 := by rwa [eval_restrictKer]
    have hsig : signOfFace A'' R.val i = 0 := by
      rw [signOfFace_eq_signVector hv, signVector_apply, hev'']; simp
    have hvspan_top : vectorSpan ℝ R.val.val = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [← faceDim_def, R.property])
    have hA''0 : (A'' i).1 = 0 := LinearMap.ext fun w ↦ by
      have hw : w ∈ vectorSpan ℝ (faceOfSign A'' (signOfFace A'' R.val)) := by
        rw [faceOfSign_signOfFace, hvspan_top]; trivial
      exact map_eq_zero_of_mem_vectorSpan_faceOfSign A'' (signOfFace A'' R.val) hsig hw
    have hker_le : K ≤ LinearMap.ker (A (some i)).1 := fun w hw ↦ by
      have := LinearMap.congr_fun hA''0 ⟨w, hw⟩
      simpa [A'', restrictKer] using this
    have hz_none : x₀ + v.val ∈ affineHyperplaneSet (A none) := by
      rw [mem_affineHyperplaneSet_iff, map_add, LinearMap.mem_ker.mp v.property, add_zero]
      exact sub_eq_zero.mp (eval_def (A none) x₀ ▸ hx₀)
    have hz_i : x₀ + v.val ∈ affineHyperplaneSet (A (some i)) :=
      mem_affineHyperplaneSet_iff.mpr (sub_eq_zero.mp (eval_def (A (some i)) (x₀ + v.val) ▸ hev0))
    exact huniq i hi0 (affineHyperplaneSet_eq_of_ker_le hlin hi0 hker_le hz_none hz_i)
  have hR_dim : ∀ R : FaceOfDim A'' (Module.finrank ℝ K),
      faceDim (faceAt A' (x₀ + R.val.property.1.choose.val)).val = D := fun R ↦ by
    rw [faceDim_def, vectorSpan_faceAt_eq_top_of_ker A' (x₀ + R.val.property.1.choose.val)
      (hR_zero R R.val.property.1.choose R.val.property.1.choose_spec), finrank_top]
  have hR_split : ∀ R : FaceOfDim A'' (Module.finrank ℝ K),
      (⟨faceAt A' (x₀ + R.val.property.1.choose.val), hR_dim R⟩ : FaceOfDim A' D) ∈ splitG := by
    intro R
    set v := R.val.property.1.choose
    set z := x₀ + v.val
    refine Finset.mem_filter.mpr
      ⟨@Finset.mem_univ (FaceOfDim A' D) (instFintypeFaceOfDim A' D) _,
        ⟨z, self_mem_faceOfPoint A' z, ?_⟩, ?_⟩
    · rw [eval_def, map_add, LinearMap.mem_ker.mp v.property, add_zero]; exact hx₀
    · obtain ⟨w, hw⟩ : ∃ w : V, (A none).1 w ≠ 0 := by
        by_contra h; push Not at h; exact hlin (LinearMap.ext h)
      have hw_span : w ∈ vectorSpan ℝ (faceAt A' z).val := by
        rw [vectorSpan_faceAt_eq_top_of_ker A' z
            (hR_zero R v R.val.property.1.choose_spec)]; trivial
      obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face (faceAt A' z)
        (self_mem_faceOfPoint A' z) hw_span
      refine ⟨z + (ε / 2) • w, hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith), ?_⟩
      rw [eval_add_smul, show eval (A none) z = 0 by
        rw [eval_def, map_add, LinearMap.mem_ker.mp v.property, add_zero]; exact hx₀, zero_add]
      exact mul_ne_zero (half_pos hε).ne' hw
  let φ : FaceOfDim A'' (Module.finrank ℝ K) → splitG := fun R ↦
    ⟨⟨faceAt A' (x₀ + R.val.property.1.choose.val), hR_dim R⟩, hR_split R⟩
  have hφ_inj : Function.Injective φ := by
    intro R₁ R₂ hEq
    have hEq1 : faceAt A' (x₀ + R₁.val.property.1.choose.val) =
        faceAt A' (x₀ + R₂.val.property.1.choose.val) :=
      congrArg (fun x : splitG ↦ x.val.val) hEq
    rw [faceAt_eq_iff] at hEq1
    have hs : signVector A'' R₁.val.property.1.choose =
        signVector A'' R₂.val.property.1.choose := by
      rw [signVector_restrictKer, signVector_restrictKer]
      funext i; exact congrFun hEq1 i
    have hface : faceAt A'' R₁.val.property.1.choose = faceAt A'' R₂.val.property.1.choose :=
      (faceAt_eq_iff _ _ _).mpr hs
    rw [faceAt_eq_of_mem R₁.val.property.1.choose_spec, faceAt_eq_of_mem
        R₂.val.property.1.choose_spec] at hface
    exact FaceOfDim.ext hface
  have hcard_le : Fintype.card (FaceOfDim A'' (Module.finrank ℝ K)) ≤ splitG.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj
  exact (Nat.add_le_add_left hcard_le _).trans hsum_ge

private lemma card_affineFlat_le_faceOfDim_aux :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (A : Fin n → (V →ₗ[ℝ] ℝ) × ℝ),
      Fintype.card (AffineFlat A) ≤ Fintype.card (FaceOfDim A (Module.finrank ℝ V))
  | 0, V, _, _, _, A => by
    have hflat_le : Fintype.card (AffineFlat A) ≤ 1 := by
      rw [Fintype.card_le_one_iff_subsingleton]
      refine ⟨fun X Y ↦ AffineFlat.ext ?_⟩
      obtain ⟨_, SX, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.property
      obtain ⟨_, SY, _, hSY⟩ := mem_affineFlatFinset_iff.mp Y.property
      rw [Subsingleton.elim SX ∅] at hSX
      rw [Subsingleton.elim SY ∅] at hSY
      rw [AffineFlat.set_def, AffineFlat.set_def, ← hSX, ← hSY]
    have hface_pos : 1 ≤ Fintype.card (FaceOfDim A (Module.finrank ℝ V)) :=
      Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨⟨faceAt A 0, by
        rw [faceDim_def, vectorSpan_faceAt_eq_top_of_ker A 0 (fun i ↦ Fin.elim0 i), finrank_top]⟩⟩)
    exact hflat_le.trans hface_pos
  | n + 1, V, _, _, _, A => by
    classical
    let e : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o ↦ o.elim 0 Fin.succ
        invFun := Fin.cases none some
        left_inv := fun o ↦ by cases o <;> rfl
        right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← card_affineFlat_equiv A e, ← card_faceOfDim_equiv A e (Module.finrank ℝ V)]
    let B := A ∘ e
    by_cases hdeg : (B none).1 = 0 ∨ affineHyperplaneSet (B none) = ∅ ∨
        ∃ i : Fin n, (B (some i)).1 ≠ 0 ∧
          affineHyperplaneSet (B (some i)) = affineHyperplaneSet (B none)
    · have h1 := card_affineFlat_option_le_degenerate B hdeg
      have ih := card_affineFlat_le_faceOfDim_aux n (B ∘ Option.some)
      have h2 : Fintype.card (FaceOfDim (B ∘ Option.some) (Module.finrank ℝ V)) ≤
          Fintype.card (FaceOfDim B (Module.finrank ℝ V)) := by
        let g : FaceOfDim B (Module.finrank ℝ V) →
            FaceOfDim (B ∘ Option.some) (Module.finrank ℝ V) := fun F ↦
          ⟨coarsenFace B Option.some F.val, le_antisymm (faceDim_le_finrank _)
            (F.property.symm.trans_le (faceDim_mono (subset_coarsenFace B Option.some F.val)))⟩
        exact Fintype.card_le_of_surjective g (coarsenFace_faceOfDim_surjective B Option.some)
      exact (h1.trans ih).trans h2
    · push Not at hdeg
      obtain ⟨hlin, ⟨x₀, hx₀'⟩, huniq⟩ := hdeg
      have hx₀ : eval (B none) x₀ = 0 :=
        sub_eq_zero.mpr (mem_affineHyperplaneSet_iff.mp hx₀')
      have h1 := card_affineFlat_option_le_cutting B hlin hx₀ huniq
      have ih1 := card_affineFlat_le_faceOfDim_aux n (B ∘ Option.some)
      have ih2 := card_affineFlat_le_faceOfDim_aux n (restrictKer B x₀)
      have h2 := card_faceOfDim_option_ge_cutting B hlin hx₀ huniq
      exact h1.trans ((Nat.add_le_add ih1 ih2).trans h2)

end ZuevHelpers

section ZuevTheorem

/-- **Zuev's lower bound**: for any finite real affine hyperplane arrangement `A` on a
finite-dimensional real vector space `V` (with no general-position, simplicity, or non-degeneracy
hypotheses), the number of full-dimensional regions (`FaceOfDim A (Module.finrank ℝ V)`) is at
least the number of affine intersection flats (`AffineFlat A`). -/
theorem card_affineFlat_le_faceOfDim {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    Fintype.card (AffineFlat A) ≤ Fintype.card (FaceOfDim A (Module.finrank ℝ V)) := by
  let e := (Fintype.equivFin ι).symm
  rw [← card_affineFlat_equiv A e, ← card_faceOfDim_equiv A e (Module.finrank ℝ V)]
  exact card_affineFlat_le_faceOfDim_aux (Fintype.card ι) (A ∘ e)

end ZuevTheorem

/-! ### Part 2: Topological regions (`ConnectedComponents`) bijection -/

section TopologicalRegions

variable {ι V : Type*}

/-- The set `{v : V | ∀ i, eval (A i) v ≠ 0}` equals `(⋃ i, affineHyperplaneSet (A i))ᶜ`. -/
theorem complement_iUnion_affineHyperplaneSet_eq [AddCommGroup V] [Module ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    {v : V | ∀ i, eval (A i) v ≠ 0} = (⋃ i, affineHyperplaneSet (A i))ᶜ := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, mem_affineHyperplaneSet_iff,
    eval_def, sub_ne_zero, not_exists]

section FaceProperties

variable [AddCommGroup V] [Module ℝ V]

/-- If `v` lies in `{v : V | ∀ i, eval (A i) v ≠ 0}` for a finite arrangement `A`, then
`faceAt A v` has affine dimension `Module.finrank ℝ V`. -/
theorem faceDim_faceAt_of_mem_complement [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {v : V}
    (hv : ∀ i, eval (A i) v ≠ 0) :
    faceDim (faceAt A v).val = Module.finrank ℝ V := by
  rw [faceDim_def, vectorSpan_faceAt_eq_top_of_ker A v (fun i hi ↦ (hv i hi).elim), finrank_top]

/-- Under `∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0`, every full-dimensional face of `A` is contained in
the arrangement complement `{v : V | ∀ i, eval (A i) v ≠ 0}`. -/
theorem faceOfDim_subset_complement [FiniteDimensional ℝ V] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hA : ∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0) (F : FaceOfDim A (Module.finrank ℝ V)) :
    F.val.val ⊆ {v : V | ∀ i, eval (A i) v ≠ 0} := by
  intro v hv i hev0
  have hvspan : vectorSpan ℝ F.val.val = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← faceDim_def, F.property])
  have hsig : signOfFace A F.val i = 0 := by
    rw [signOfFace_eq_signVector hv, signVector_apply, hev0]; simp
  have hlin0 : (A i).1 = 0 := LinearMap.ext fun w ↦ by
    have hw : w ∈ vectorSpan ℝ (faceOfSign A (signOfFace A F.val)) := by
      rw [faceOfSign_signOfFace, hvspan]; trivial
    exact map_eq_zero_of_mem_vectorSpan_faceOfSign A (signOfFace A F.val) hsig hw
  have hconst0 : (A i).2 = 0 := by
    rw [eval_def, hlin0, LinearMap.zero_apply, zero_sub, neg_eq_zero] at hev0
    exact hev0
  rcases hA i with h1 | h2
  · exact h1 hlin0
  · exact h2 hconst0

/-- Every face of an arrangement is connected in any topological vector space over `ℝ`. -/
theorem isConnected_face [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) : IsConnected F.val :=
  F.property.convex.isConnected F.property.1

/-- Every full-dimensional face of an arrangement is connected in any topological vector space over
`ℝ`. -/
theorem isConnected_faceOfDim [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : FaceOfDim A (Module.finrank ℝ V)) : IsConnected F.val.val :=
  isConnected_face A F.val

end FaceProperties

section Topology

variable [Finite ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- Every full-dimensional face `F : FaceOfDim A (Module.finrank ℝ V)` of a finite arrangement in
a finite-dimensional Hausdorff real topological vector space is open. -/
theorem isOpen_faceOfDim (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F : FaceOfDim A (Module.finrank ℝ V)) : IsOpen F.val.val := by
  have hF_eq : F.val.val =
      ⋂ i : ι, {v : V | SignType.sign (eval (A i) v) = signOfFace A F.val i} := by
    ext v
    rw [← faceOfSign_signOfFace A F.val, mem_faceOfSign_iff, funext_iff, Set.mem_iInter]
    exact forall_congr' fun i ↦ by rw [signVector_apply, Set.mem_ofPred_eq]
  rw [hF_eq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun v : V ↦ eval (A i) v) := by
    simp_rw [eval_def]
    exact (A i).1.continuous_of_finiteDimensional.sub continuous_const
  cases hσ : signOfFace A F.val i with
  | zero =>
    have hvspan : vectorSpan ℝ F.val.val = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [← faceDim_def, F.property])
    have hlin0 : (A i).1 = 0 := LinearMap.ext fun w ↦ by
      have hw : w ∈ vectorSpan ℝ (faceOfSign A (signOfFace A F.val)) := by
        rw [faceOfSign_signOfFace, hvspan]; trivial
      exact map_eq_zero_of_mem_vectorSpan_faceOfSign A (signOfFace A F.val) hσ hw
    obtain ⟨x₀, hx₀⟩ := F.val.property.1
    have hev0 : eval (A i) x₀ = 0 :=
      sign_eq_zero_iff.mp ((congrFun (signOfFace_eq_signVector hx₀).symm i).trans hσ)
    have hconst0 : (A i).2 = 0 := by
      rw [eval_def, hlin0, LinearMap.zero_apply, zero_sub, neg_eq_zero] at hev0; exact hev0
    have huniv : {v : V | SignType.sign (eval (A i) v) = SignType.zero} = Set.univ := by
      ext v; simp [eval_def, hlin0, hconst0]
    rw [huniv]; exact isOpen_univ
  | pos =>
    have heq : {v : V | SignType.sign (eval (A i) v) = SignType.pos} =
        (fun v : V ↦ eval (A i) v) ⁻¹' Set.Ioi 0 := by
      ext v; simp [SignType.pos_eq_one, sign_eq_one_iff]
    rw [heq]; exact isOpen_Ioi.preimage hcont
  | neg =>
    have heq : {v : V | SignType.sign (eval (A i) v) = SignType.neg} =
        (fun v : V ↦ eval (A i) v) ⁻¹' Set.Iio 0 := by
      ext v; simp [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
    rw [heq]; exact isOpen_Iio.preimage hcont

private lemma isClopen_preimage_faceOfDim (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F : FaceOfDim A (Module.finrank ℝ V)) :
    IsClopen (Subtype.val ⁻¹' F.val.val : Set {v : V | ∀ i, eval (A i) v ≠ 0}) := by
  have hopen : ∀ G : FaceOfDim A (Module.finrank ℝ V),
      IsOpen (Subtype.val ⁻¹' G.val.val : Set {v : V | ∀ i, eval (A i) v ≠ 0}) := fun G ↦
    (isOpen_faceOfDim A G).preimage continuous_subtypeVal
  refine ⟨?_, hopen F⟩
  rw [← isOpen_compl_iff]
  have hcompl : (Subtype.val ⁻¹' F.val.val : Set {v : V | ∀ i, eval (A i) v ≠ 0})ᶜ =
      ⋃ (G : FaceOfDim A (Module.finrank ℝ V)) (_ : G ≠ F),
        (Subtype.val ⁻¹' G.val.val : Set {v : V | ∀ i, eval (A i) v ≠ 0}) := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
    constructor
    · intro hv
      refine ⟨⟨faceAt A v.val, faceDim_faceAt_of_mem_complement A v.property⟩, ?_,
        self_mem_faceOfPoint A v.val⟩
      intro hEq
      have hF : (faceAt A v.val) = F.val := congrArg Subtype.val hEq
      exact hv (hF ▸ self_mem_faceOfPoint A v.val)
    · rintro ⟨G, hGF, hvG⟩ hvF
      have hdisj : Disjoint G.val.val F.val.val :=
        G.val.property.disjoint_of_ne F.val.property (fun h ↦ hGF (FaceOfDim.ext (Face.ext h)))
      exact Set.disjoint_left.mp hdisj hvG hvF
  rw [hcompl]
  exact isOpen_iUnion fun G ↦ isOpen_iUnion fun _ ↦ hopen G

/-- Canonical equivalence between the full-dimensional faces `FaceOfDim A (Module.finrank ℝ V)` and
the topological connected components of `{v : V | ∀ i, eval (A i) v ≠ 0}`, valid whenever every
hyperplane `(A i)` has `(A i).1 ≠ 0 ∨ (A i).2 ≠ 0`. -/
noncomputable def faceOfDimEquivConnectedComponents (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hA : ∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0) :
    FaceOfDim A (Module.finrank ℝ V) ≃ ConnectedComponents {v : V | ∀ i, eval (A i) v ≠ 0} where
  toFun F :=
    ConnectedComponents.mk ⟨F.val.property.1.choose,
      faceOfDim_subset_complement A hA F F.val.property.1.choose_spec⟩
  invFun := Quotient.lift
    (fun v : {v : V | ∀ i, eval (A i) v ≠ 0} ↦
      (⟨faceAt A v.val, faceDim_faceAt_of_mem_complement A v.property⟩ : FaceOfDim A
          (Module.finrank ℝ V)))
    (fun v₁ v₂ (hEq : connectedComponent v₁ = connectedComponent v₂) ↦ by
      have hcl := isClopen_preimage_faceOfDim A
        ⟨faceAt A v₂.val, faceDim_faceAt_of_mem_complement A v₂.property⟩
      have hv₁ : v₁ ∈ connectedComponent v₂ := hEq ▸ mem_connectedComponent
      have hv₁F : v₁ ∈ (Subtype.val ⁻¹' (faceAt A v₂.val).val : Set {v : V | ∀ i, eval
          (A i) v ≠ 0}) :=
        hcl.connectedComponent_subset (self_mem_faceOfPoint A v₂.val) hv₁
      exact FaceOfDim.ext (faceAt_eq_of_mem hv₁F))
  left_inv F := by
    apply FaceOfDim.ext; dsimp only
    exact faceAt_eq_of_mem F.val.property.1.choose_spec
  right_inv c := by
    obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk ⟨(faceAt A v.val).property.1.choose, _⟩ = ConnectedComponents.mk v
    rw [ConnectedComponents.coe_eq_coe']
    let F : FaceOfDim A (Module.finrank ℝ V) :=
      ⟨faceAt A v.val, faceDim_faceAt_of_mem_complement A v.property⟩
    have hpre : IsPreconnected
        (Subtype.val ⁻¹' F.val.val : Set {v : V | ∀ i, eval (A i) v ≠ 0}) := by
      have himg : Subtype.val ''
          (Subtype.val ⁻¹' F.val.val : Set {v : V | ∀ i, eval (A i) v ≠ 0}) = F.val.val := by
        rw [Set.image_preimage_eq_iff, Subtype.range_val]
        exact faceOfDim_subset_complement A hA F
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
        (himg.symm ▸ (isConnected_faceOfDim A F).isPreconnected)
    exact hpre.subset_connectedComponent (self_mem_faceOfPoint A v.val)
        (faceAt A v.val).property.1.choose_spec

@[simp]
lemma faceOfDimEquivConnectedComponents_apply (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hA : ∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0) (F : FaceOfDim A (Module.finrank ℝ V)) :
    faceOfDimEquivConnectedComponents A hA F =
      ConnectedComponents.mk ⟨F.val.property.1.choose,
        faceOfDim_subset_complement A hA F F.val.property.1.choose_spec⟩ := rfl

/-- Evaluation of `faceOfDimEquivConnectedComponents` at any point `x ∈ F.1.1`. -/
lemma faceOfDimEquivConnectedComponents_eq_mk_of_mem (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hA : ∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0) (F : FaceOfDim A (Module.finrank ℝ V))
    {x : V} (hx : x ∈ F.val.val) :
    faceOfDimEquivConnectedComponents A hA F =
      ConnectedComponents.mk ⟨x, faceOfDim_subset_complement A hA F hx⟩ :=
  (faceOfDimEquivConnectedComponents A hA).eq_symm_apply.mp
    (FaceOfDim.ext (faceAt_eq_of_mem hx).symm)

@[simp]
lemma faceOfDimEquivConnectedComponents_symm_apply (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hA : ∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0) (v : {v : V | ∀ i, eval (A i) v ≠ 0}) :
    ((faceOfDimEquivConnectedComponents A hA).symm (ConnectedComponents.mk v)).val =
      faceAt A v.val := rfl

/-- The arrangement complement `{v : V | ∀ i, eval (A i) v ≠ 0}` has finitely many connected
components whenever `∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0`. -/
theorem finite_connectedComponents_complement (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hA : ∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0) :
    Finite (ConnectedComponents {v : V | ∀ i, eval (A i) v ≠ 0}) :=
  Finite.of_equiv _ (faceOfDimEquivConnectedComponents A hA)

end Topology

section TopologicalBounds

variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- **Topological Zuev lower bound (`Nat.card` version)**: for a finite arrangement `A` with
`∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0`, the number of affine flats is at most `Nat.card` of the
connected components of `{v : V | ∀ i, eval (A i) v ≠ 0}`. -/
theorem natCard_affineFlat_le_connectedComponents [Fintype ι]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (hA : ∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0) :
    Nat.card (AffineFlat A) ≤
      Nat.card (ConnectedComponents {v : V | ∀ i, eval (A i) v ≠ 0}) := by
  rw [Nat.card_eq_fintype_card, ← Nat.card_congr (faceOfDimEquivConnectedComponents A hA),
    Nat.card_eq_fintype_card]
  exact card_affineFlat_le_faceOfDim A

/-- **Topological Zuev lower bound (`Fintype.card` version)**: for a finite arrangement `A` with
`∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0`, `Fintype.card (AffineFlat A)` is at most `Fintype.card` of the
connected components of `{v : V | ∀ i, eval (A i) v ≠ 0}`. -/
theorem card_affineFlat_le_connectedComponents [Fintype ι]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (hA : ∀ i, (A i).1 ≠ 0 ∨ (A i).2 ≠ 0)
    [Fintype (ConnectedComponents {v : V | ∀ i, eval (A i) v ≠ 0})] :
    Fintype.card (AffineFlat A) ≤
      Fintype.card (ConnectedComponents {v : V | ∀ i, eval (A i) v ≠ 0}) := by
  rw [← Fintype.card_congr (faceOfDimEquivConnectedComponents A hA)]
  exact card_affineFlat_le_faceOfDim A

/-- `Nat.card` topological Zuev bound under `IsNonzeroAffine A`. -/
theorem natCard_affineFlat_le_connectedComponents_of_isNonzeroAffine [Fintype ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsNonzeroAffine A) :
    Nat.card (AffineFlat A) ≤
      Nat.card (ConnectedComponents {v : V | ∀ i, eval (A i) v ≠ 0}) :=
  natCard_affineFlat_le_connectedComponents A (fun i ↦ Or.inl ((isNonzeroAffine_def A).mp hA i))

/-- `Fintype.card` topological Zuev bound under `IsNonzeroAffine A`. -/
theorem card_affineFlat_le_connectedComponents_of_isNonzeroAffine [Fintype ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : IsNonzeroAffine A)
    [Fintype (ConnectedComponents {v : V | ∀ i, eval (A i) v ≠ 0})] :
    Fintype.card (AffineFlat A) ≤
      Fintype.card (ConnectedComponents {v : V | ∀ i, eval (A i) v ≠ 0}) :=
  card_affineFlat_le_connectedComponents A (fun i ↦ Or.inl ((isNonzeroAffine_def A).mp hA i))

end TopologicalBounds

end TopologicalRegions

/-! ### Part 3: Resilience and central inner-product arrangements -/

section Resilience

/-- A subset `I : Set ι` is *resilient* for a family `x : ι → V` over a semiring `K` if no
vector `x i` with `i ∉ I` lies in `Submodule.span K (x '' I)`. -/
def IsResilient (K : Type*) {ι V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (x : ι → V) (I : Set ι) : Prop :=
  ∀ i ∉ I, x i ∉ Submodule.span K (x '' I)

lemma isResilient_def (K : Type*) {ι V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (x : ι → V) (I : Set ι) :
    IsResilient K x I ↔ ∀ i ∉ I, x i ∉ Submodule.span K (x '' I) := Iff.rfl

@[simp, grind =]
lemma isResilient_iff (K : Type*) {ι V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (x : ι → V) (I : Set ι) :
    IsResilient K x I ↔ ∀ i ∉ I, x i ∉ Submodule.span K (x '' I) := Iff.rfl

/-- Finite type instance for finite resilient subsets of `x : ι → V` when `ι` is finite. -/
noncomputable instance instFintypeSubtypeIsResilient (K : Type*) {ι V : Type*} [Finite ι]
    [Semiring K] [AddCommMonoid V] [Module K V] (x : ι → V) :
    Fintype {I : Finset ι // IsResilient K x (I : Set ι)} :=
  @Fintype.ofFinite _ Subtype.finite

/-- The central hyperplane arrangement in a real inner-product space `V` determined by a vector
family `x : ι → V`, associating to each `i` the hyperplane `{v : V | ⟪x i, v⟫_ℝ = 0}`. -/
noncomputable def centralInnerArrangement {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : ι → V) : ι → (V →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ ((innerSL ℝ (x i) : V →ₗ[ℝ] ℝ), 0)

lemma centralInnerArrangement_def {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : ι → V) :
    centralInnerArrangement x = fun i ↦ ((innerSL ℝ (x i) : V →ₗ[ℝ] ℝ), 0) := rfl

@[simp, grind =]
lemma eval_centralInnerArrangement {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : ι → V) (i : ι) (v : V) :
    eval (centralInnerArrangement x i) v = ⟪x i, v⟫_ℝ := by
  simp [centralInnerArrangement_def, eval_def]

/-- The hyperplane set of `centralInnerArrangement x i` is `{v : V | ⟪x i, v⟫_ℝ = 0}`. -/
lemma affineHyperplaneSet_centralInnerArrangement {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : ι → V) (i : ι) :
    affineHyperplaneSet (centralInnerArrangement x i) = {v : V | ⟪x i, v⟫_ℝ = 0} := by
  ext v; simp [affineHyperplaneSet_def, centralInnerArrangement_def]

lemma isNonzeroAffine_centralInnerArrangement_iff {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : ι → V) :
    IsNonzeroAffine (centralInnerArrangement x) ↔ ∀ i, x i ≠ 0 := by
  simp only [isNonzeroAffine_def, centralInnerArrangement_def]
  refine forall_congr' fun i ↦ ⟨fun h h0 ↦ h ?_, fun h h0 ↦ h ?_⟩
  · ext v; simp [h0]
  · have hinner := LinearMap.congr_fun h0 (x i)
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      LinearMap.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hinner
    exact hinner

section ResilientBounds

private lemma mem_orthogonal_span_image_iff {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : ι → V) (I : Set ι) (v : V) :
    v ∈ (Submodule.span ℝ (x '' I))ᗮ ↔ ∀ i ∈ I, ⟪x i, v⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i hi ↦ h (x i) (Submodule.subset_span ⟨i, hi, rfl⟩), fun h u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨i, hi, rfl⟩ := hu
    exact h i hi
  | zero => exact inner_zero_left v
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul r a _ ha => rw [inner_smul_left, starRingEnd_apply, star_trivial, ha, mul_zero]

/-- For any finite subset `I : Finset ι`, `(Submodule.span ℝ (x '' (I : Set ι)))ᗮ` belongs to
`affineFlatFinset (centralInnerArrangement x)` (witnessed by `I.filter (fun i ↦ x i ≠ 0)`). -/
theorem mem_affineFlatFinset_orthogonal_span {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : ι → V) (I : Finset ι) :
    ((Submodule.span ℝ (x '' (I : Set ι)))ᗮ : Set V) ∈
      affineFlatFinset (centralInnerArrangement x) := by
  classical
  rw [mem_affineFlatFinset_iff]
  refine ⟨⟨0, (Submodule.span ℝ (x '' (I : Set ι)))ᗮ.zero_mem⟩,
    I.filter (fun i ↦ x i ≠ 0), fun i hi ↦ ?_, ?_⟩
  · have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    intro h0
    have hinner := LinearMap.congr_fun h0 (x i)
    simp only [centralInnerArrangement_def, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, LinearMap.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hinner
    exact hxi hinner
  · ext v
    simp only [Set.mem_iInter, Finset.mem_filter, SetLike.mem_coe,
      mem_orthogonal_span_image_iff, affineHyperplaneSet_centralInnerArrangement,
      Set.mem_ofPred_eq]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ h i (Finset.mem_coe.mpr hi.1)⟩
    by_cases hxi : x i = 0
    · simp [hxi]
    · exact h i ⟨hi, hxi⟩

section ResilientBoundsFin

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Canonical injection from finite resilient subsets of `x : ι → V` into
`AffineFlat (centralInnerArrangement x)`, sending `I` to `(Submodule.span ℝ (x '' I))ᗮ`
(realized as the intersection over `I.filter (fun i ↦ x i ≠ 0)`). -/
noncomputable def flatOfResilientInj (x : ι → V) :
    {I : Finset ι // IsResilient ℝ x (I : Set ι)} ↪ AffineFlat (centralInnerArrangement x) where
  toFun I :=
    ⟨OrderDual.toDual ((Submodule.span ℝ (x '' (I.val : Set ι)))ᗮ : Set V),
      mem_affineFlatFinset_orthogonal_span x I.val⟩
  inj' I₁ I₂ hEq := by
    have hset : ((Submodule.span ℝ (x '' (I₁.val : Set ι)))ᗮ : Set V) =
        ((Submodule.span ℝ (x '' (I₂.val : Set ι)))ᗮ : Set V) :=
      congrArg AffineFlat.set hEq
    have hsub : (Submodule.span ℝ (x '' (I₁.val : Set ι)))ᗮ =
        (Submodule.span ℝ (x '' (I₂.val : Set ι)))ᗮ := SetLike.coe_injective hset
    have hspan : Submodule.span ℝ (x '' (I₁.val : Set ι)) =
        Submodule.span ℝ (x '' (I₂.val : Set ι)) :=
      Submodule.orthogonalComplement_eq_orthogonalComplement.mp hsub
    apply Subtype.ext; ext i; constructor <;> intro hi
    · by_contra hni
      have hmem : x i ∈ Submodule.span ℝ (x '' (I₂.val : Set ι)) := by
        rw [← hspan]; exact Submodule.subset_span ⟨i, hi, rfl⟩
      exact I₂.property i hni hmem
    · by_contra hni
      have hmem : x i ∈ Submodule.span ℝ (x '' (I₁.val : Set ι)) := by
        rw [hspan]; exact Submodule.subset_span ⟨i, hi, rfl⟩
      exact I₁.property i hni hmem

@[simp]
lemma set_flatOfResilientInj (x : ι → V) (I : {I : Finset ι // IsResilient ℝ x (I : Set ι)}) :
    (flatOfResilientInj x I).set = ((Submodule.span ℝ (x '' (I.val : Set ι)))ᗮ : Set V) := rfl

/-- The number of resilient subsets of `x : ι → V` is at most the number of affine flats of
`centralInnerArrangement x`. -/
theorem card_resilient_le_affineFlat (x : ι → V)
    [Fintype {I : Finset ι // IsResilient ℝ x (I : Set ι)}] :
    Fintype.card {I : Finset ι // IsResilient ℝ x (I : Set ι)} ≤
      Fintype.card (AffineFlat (centralInnerArrangement x)) :=
  Fintype.card_le_of_injective _ (flatOfResilientInj x).injective

end ResilientBoundsFin

variable {ι V : Type*} [Finite ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The number of resilient subsets of `x : ι → V` is at most the number of full-dimensional
regions of `centralInnerArrangement x`. -/
theorem card_resilient_le_faceOfDim (x : ι → V)
    [Fintype {I : Finset ι // IsResilient ℝ x (I : Set ι)}] :
    Fintype.card {I : Finset ι // IsResilient ℝ x (I : Set ι)} ≤
      Fintype.card (FaceOfDim (centralInnerArrangement x) (Module.finrank ℝ V)) := by
  have := Fintype.ofFinite ι
  exact (card_resilient_le_affineFlat x).trans
    (card_affineFlat_le_faceOfDim (centralInnerArrangement x))

/-- Under `∀ i, x i ≠ 0`, the number of resilient subsets of `x` is at most `Nat.card` of the
connected components of `{v : V | ∀ i, eval (centralInnerArrangement x i) v ≠ 0}`. -/
theorem natCard_resilient_le_connectedComponents (x : ι → V) (hx : ∀ i, x i ≠ 0)
    [Fintype {I : Finset ι // IsResilient ℝ x (I : Set ι)}] :
    Fintype.card {I : Finset ι // IsResilient ℝ x (I : Set ι)} ≤
      Nat.card (ConnectedComponents {v : V | ∀ i, eval (centralInnerArrangement x i) v ≠ 0}) := by
  have := Fintype.ofFinite ι
  have hnz : IsNonzeroAffine (centralInnerArrangement x) :=
    (isNonzeroAffine_centralInnerArrangement_iff x).mpr hx
  have hle := natCard_affineFlat_le_connectedComponents_of_isNonzeroAffine hnz
  rw [Nat.card_eq_fintype_card] at hle
  exact (card_resilient_le_affineFlat x).trans hle

/-- Under `∀ i, x i ≠ 0`, the number of resilient subsets of `x` is at most `Fintype.card` of the
connected components of `{v : V | ∀ i, eval (centralInnerArrangement x i) v ≠ 0}`. -/
theorem card_resilient_le_connectedComponents (x : ι → V) (hx : ∀ i, x i ≠ 0)
    [Fintype {I : Finset ι // IsResilient ℝ x (I : Set ι)}]
    [Fintype (ConnectedComponents {v : V | ∀ i, eval (centralInnerArrangement x i) v ≠ 0})] :
    Fintype.card {I : Finset ι // IsResilient ℝ x (I : Set ι)} ≤
      Fintype.card
        (ConnectedComponents {v : V | ∀ i, eval (centralInnerArrangement x i) v ≠ 0}) := by
  have := Fintype.ofFinite ι
  exact (card_resilient_le_affineFlat x).trans
    (card_affineFlat_le_connectedComponents_of_isNonzeroAffine
      ((isNonzeroAffine_centralInnerArrangement_iff x).mpr hx))

end ResilientBounds

end Resilience

/-! ### Part 4: Concrete witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def twoVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma twoVec_apply (a b : ℝ) (i : Fin 2) :
    twoVec a b i = ![a, b] i := rfl

/-- Positive tightness witness: for the standard orthonormal basis `e₀, e₁` of
`EuclideanSpace ℝ (Fin 2)`, every subset of `Fin 2` is resilient, giving `4` resilient subsets,
`4` affine flats, `4` full-dimensional faces, and `4` connected components (`4 ≤ 4`). -/
theorem zuev_witness_fin_two_ortho :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
    let A := centralInnerArrangement x
    Fintype.card {I : Finset (Fin 2) // IsResilient ℝ x (I : Set (Fin 2))} = 4 ∧
    Fintype.card (AffineFlat A) = 4 ∧
    Fintype.card (FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) = 4 ∧
    Nat.card (ConnectedComponents {v : EuclideanSpace ℝ (Fin 2) | ∀ i, eval (A i) v ≠ 0}) = 4 := by
  classical
  intro x A
  have hres_all : ∀ I : Finset (Fin 2), IsResilient ℝ x (I : Set (Fin 2)) := by
    intro I i hi
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.notMem_span_image hi
  have hres_card : Fintype.card {I : Finset (Fin 2) // IsResilient ℝ x (I : Set (Fin 2))} = 4 := by
    let e : {I : Finset (Fin 2) // IsResilient ℝ x (I : Set (Fin 2))} ≃ Finset (Fin 2) :=
      { toFun := fun I ↦ I.val
        invFun := fun I ↦ ⟨I, hres_all I⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_finset, Fintype.card_fin]
    norm_num
  have hflat_ge : 4 ≤ Fintype.card (AffineFlat A) :=
    hres_card ▸ card_resilient_le_affineFlat x
  have hflat_le : Fintype.card (AffineFlat A) ≤ 4 := by
    let f : Finset (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun S ↦
      ⋂ i ∈ S.filter (fun i ↦ (A i).1 ≠ 0), affineHyperplaneSet (A i)
    have himg : (Finset.univ.image f : Finset (Set (EuclideanSpace ℝ (Fin 2)))).card ≤ 4 := by
      exact (Finset.card_image_le).trans (by simp)
    have hcard_set : Fintype.card (AffineFlat A) =
        (affineFlatFinset A).card := by
      let e : AffineFlat A ≃ affineFlatFinset A :=
        { toFun := fun X ↦ ⟨X.set, X.property⟩
          invFun := fun X ↦ ⟨OrderDual.toDual X.val, X.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_coe]
    have hsub : affineFlatFinset A ⊆ Finset.univ.image f := by
      intro X hX
      rw [affineFlatFinset_def] at hX
      obtain ⟨T, hT⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hX).1
      exact Finset.mem_image.mpr ⟨T, Finset.mem_univ T, hT.2⟩
    rw [hcard_set]
    exact (Finset.card_le_card hsub).trans himg
  have hflat_card : Fintype.card (AffineFlat A) = 4 := le_antisymm hflat_le hflat_ge
  have hx_ne : ∀ i : Fin 2, x i ≠ 0 :=
    fun i ↦ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero i
  have hnz_A : ∀ i : Fin 2, (A i).1 ≠ 0 :=
    (isNonzeroAffine_def A).mp ((isNonzeroAffine_centralInnerArrangement_iff x).mpr hx_ne)
  have hface_ge :
      4 ≤ Fintype.card (FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    hflat_card ▸ card_affineFlat_le_faceOfDim A
  have hface_le :
      Fintype.card (FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ≤ 4 := by
    let g : FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → (Fin 2 → Bool) :=
      fun F i ↦ decide (signOfFace A F.val i = 1)
    have hg_inj : Function.Injective g := by
      intro F₁ F₂ hEq
      have hnz : ∀ (F : FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (i : Fin 2),
          signOfFace A F.val i ≠ 0 := fun F i hi ↦ by
        obtain ⟨v, hv⟩ := F.val.property.1
        have hev0 : eval (A i) v = 0 :=
          sign_eq_zero_iff.mp ((congrFun (signOfFace_eq_signVector hv).symm i).trans hi)
        exact faceOfDim_subset_complement A (fun j ↦ Or.inl (hnz_A j)) F hv i hev0
      have hsEq : signOfFace A F₁.val = signOfFace A F₂.val := by
        funext i
        have hi := congrFun hEq i
        cases h1 : signOfFace A F₁.val i <;> cases h2 : signOfFace A F₂.val i
        all_goals first
          | rfl
          | exact (hnz F₁ i h1).elim
          | exact (hnz F₂ i h2).elim
          | (simp [g, h1, h2] at hi)
      exact FaceOfDim.ext (signOfFace_injective A hsEq)
    calc Fintype.card (FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))
      _ ≤ Fintype.card (Fin 2 → Bool) := Fintype.card_le_of_injective g hg_inj
      _ = 4 := by decide
  have hface_card :
      Fintype.card (FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) = 4 :=
    le_antisymm hface_le hface_ge
  have hcomp_card :
      Nat.card (ConnectedComponents
        {v : EuclideanSpace ℝ (Fin 2) | ∀ i, eval (A i) v ≠ 0}) = 4 := by
    rw [← Nat.card_congr (faceOfDimEquivConnectedComponents A (fun i ↦ Or.inl (hnz_A i))),
      Nat.card_eq_fintype_card, hface_card]
  exact ⟨hres_card, hflat_card, hface_card, hcomp_card⟩

private noncomputable def depTripleX : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  Fin.cases e₀ (Fin.cases e₁ (fun _ ↦ e₀ + e₁))

private lemma eval_depTripleX (v : EuclideanSpace ℝ (Fin 2)) :
    eval (centralInnerArrangement depTripleX 0) v = v 0 ∧
    eval (centralInnerArrangement depTripleX 1) v = v 1 ∧
    eval (centralInnerArrangement depTripleX 2) v = v 0 + v 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_centralInnerArrangement]; exact EuclideanSpace.basisFun_inner (Fin 2) ℝ v 0
  · rw [eval_centralInnerArrangement]; exact EuclideanSpace.basisFun_inner (Fin 2) ℝ v 1
  · rw [eval_centralInnerArrangement]
    change ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0 + EuclideanSpace.basisFun (Fin 2) ℝ 1, v⟫_ℝ =
      v 0 + v 1
    rw [inner_add_left, EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner]

private lemma eval_depTripleX_twoVec (i : Fin 3) (a b : ℝ) :
    eval (centralInnerArrangement depTripleX i) (twoVec a b) = ![a, b, a + b] i := by
  obtain ⟨h0, h1, h2⟩ := eval_depTripleX (twoVec a b)
  fin_cases i
  · simpa [twoVec_apply] using h0
  · simpa [twoVec_apply] using h1
  · simpa [twoVec_apply] using h2

private lemma twoVec_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : twoVec a b ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u : Fin 2 → ℝ)) h0
  rcases h with ha | hb
  · exact ha (by simpa [twoVec_apply] using congrFun hc 0)
  · exact hb (by simpa [twoVec_apply] using congrFun hc 1)

private lemma depTripleX_ne_zero (i : Fin 3) : depTripleX i ≠ 0 := fun hi ↦ by
  have h1 := eval_depTripleX_twoVec i 1 0
  have h2 := eval_depTripleX_twoVec i 0 1
  rw [eval_centralInnerArrangement, hi, inner_zero_left] at h1 h2
  fin_cases i
  · simp at h1
  · simp at h2
  · simp at h1

private lemma card_affineFlat_depTripleX :
    Fintype.card (AffineFlat (centralInnerArrangement depTripleX)) = 5 := by
  classical
  let A := centralInnerArrangement depTripleX
  let S_univ : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let S_0 : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 0 = 0}
  let S_1 : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 1 = 0}
  let S_2 : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 0 + v 1 = 0}
  let S_bot : Set (EuclideanSpace ℝ (Fin 2)) := {0}
  have hmem_iff : ∀ (i : Fin 3) (v : EuclideanSpace ℝ (Fin 2)),
      v ∈ affineHyperplaneSet (A i) ↔ eval (A i) v = 0 := fun i v ↦ by
    rw [affineHyperplaneSet_centralInnerArrangement, eval_centralInnerArrangement,
      Set.mem_ofPred_eq]
  have hS0 : affineHyperplaneSet (A 0) = S_0 := by
    ext v; rw [hmem_iff, (eval_depTripleX v).1]; rfl
  have hS1 : affineHyperplaneSet (A 1) = S_1 := by
    ext v; rw [hmem_iff, (eval_depTripleX v).2.1]; rfl
  have hS2 : affineHyperplaneSet (A 2) = S_2 := by
    ext v; rw [hmem_iff, (eval_depTripleX v).2.2]; rfl
  have hnz_A : ∀ i : Fin 3, (A i).1 ≠ 0 :=
    (isNonzeroAffine_def A).mp
      ((isNonzeroAffine_centralInnerArrangement_iff _).mpr depTripleX_ne_zero)
  have hsets : affineFlatFinset A = {S_univ, S_0, S_1, S_2, S_bot} := by
    ext X
    rw [mem_affineFlatFinset_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, S, _, rfl⟩
      by_cases hcard : S.card ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
        · obtain rfl := Finset.card_eq_zero.mp hc0
          exact Or.inl (by simp [S_univ])
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
          fin_cases a
          · exact Or.inr (Or.inl (by simpa using hS0))
          · exact Or.inr (Or.inr (Or.inl (by simpa using hS1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hS2))))
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hcard)
        refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        ext v
        simp only [Set.mem_iInter, S_bot, Set.mem_singleton_iff]
        refine ⟨fun hv ↦ ?_, fun h i _ ↦ ?_⟩
        · have ha0 := (hmem_iff a v).mp (hv a ha)
          have hb0 := (hmem_iff b v).mp (hv b hb)
          obtain ⟨e0, e1, e2⟩ := eval_depTripleX v
          have ha' : (a = 0 → v 0 = 0) ∧ (a = 1 → v 1 = 0) ∧ (a = 2 → v 0 + v 1 = 0) :=
            ⟨fun h ↦ by subst h; linarith, fun h ↦ by subst h; linarith,
              fun h ↦ by subst h; linarith⟩
          have hb' : (b = 0 → v 0 = 0) ∧ (b = 1 → v 1 = 0) ∧ (b = 2 → v 0 + v 1 = 0) :=
            ⟨fun h ↦ by subst h; linarith, fun h ↦ by subst h; linarith,
              fun h ↦ by subst h; linarith⟩
          have hv0 : v 0 = 0 ∧ v 1 = 0 := by
            fin_cases a <;> fin_cases b
            all_goals first
              | exact (hab rfl).elim
              | exact ⟨ha'.1 rfl, hb'.2.1 rfl⟩
              | exact ⟨ha'.1 rfl, by linarith [ha'.1 rfl, hb'.2.2 rfl]⟩
              | exact ⟨hb'.1 rfl, ha'.2.1 rfl⟩
              | exact ⟨by linarith [ha'.2.1 rfl, hb'.2.2 rfl], ha'.2.1 rfl⟩
              | exact ⟨hb'.1 rfl, by linarith [hb'.1 rfl, ha'.2.2 rfl]⟩
              | exact ⟨by linarith [hb'.2.1 rfl, ha'.2.2 rfl], hb'.2.1 rfl⟩
          ext k; fin_cases k
          · exact hv0.1
          · exact hv0.2
        · subst h; rw [hmem_iff]; dsimp only [A]
          rw [eval_centralInnerArrangement, inner_zero_right]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨0, trivial⟩, ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [S_univ]⟩
      · exact ⟨⟨0, by simp [S_0]⟩, {0}, fun i _ ↦ hnz_A i, by simpa using hS0⟩
      · exact ⟨⟨0, by simp [S_1]⟩, {1}, fun i _ ↦ hnz_A i, by simpa using hS1⟩
      · exact ⟨⟨0, by simp [S_2]⟩, {2}, fun i _ ↦ hnz_A i, by simpa using hS2⟩
      · refine ⟨⟨0, rfl⟩, {0, 1}, fun i _ ↦ hnz_A i, ?_⟩
        ext v
        simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
          forall_eq]
        rw [hS0, hS1, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        simp only [S_bot, Set.mem_singleton_iff]
        refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
        ext k; fin_cases k
        · exact h0
        · exact h1
  have hle : (affineFlatFinset A).card ≤ 5 := by
    rw [hsets]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))))
  let flats : Fin 5 → Set (EuclideanSpace ℝ (Fin 2)) := ![S_univ, S_0, S_1, S_2, S_bot]
  have hmem_flats : ∀ k : Fin 5, flats k ∈ affineFlatFinset A := fun k ↦ by
    rw [hsets]; fin_cases k <;> simp [flats]
  have hge : 5 ≤ (affineFlatFinset A).card := by
    have hsep01 : twoVec 0 1 ∈ S_0 ∧ twoVec 0 1 ∉ S_1 ∧ twoVec 0 1 ∉ S_2 ∧
        twoVec 0 1 ∉ S_bot :=
      ⟨by simp [S_0, twoVec_apply], by simp [S_1, twoVec_apply],
        by simp [S_2, twoVec_apply], twoVec_ne_zero (Or.inr one_ne_zero)⟩
    have hsep10 : twoVec 1 0 ∉ S_0 ∧ twoVec 1 0 ∈ S_1 ∧ twoVec 1 0 ∉ S_2 ∧
        twoVec 1 0 ∉ S_bot :=
      ⟨by simp [S_0, twoVec_apply], by simp [S_1, twoVec_apply],
        by simp [S_2, twoVec_apply], twoVec_ne_zero (Or.inl one_ne_zero)⟩
    have hsep1m : twoVec 1 (-1) ∉ S_0 ∧ twoVec 1 (-1) ∉ S_1 ∧ twoVec 1 (-1) ∈ S_2 ∧
        twoVec 1 (-1) ∉ S_bot :=
      ⟨by simp [S_0, twoVec_apply], by simp [S_1, twoVec_apply],
        by simp [S_2, twoVec_apply], twoVec_ne_zero (Or.inl one_ne_zero)⟩
    have hsep11 : twoVec 1 1 ∈ S_univ ∧ twoVec 1 1 ∉ S_0 ∧ twoVec 1 1 ∉ S_1 ∧
        twoVec 1 1 ∉ S_2 ∧ twoVec 1 1 ∉ S_bot :=
      ⟨trivial, by simp [S_0, twoVec_apply], by simp [S_1, twoVec_apply],
        by simp [S_2, twoVec_apply], twoVec_ne_zero (Or.inl one_ne_zero)⟩
    have hinj :
        Function.Injective (fun k : Fin 5 ↦ (⟨flats k, hmem_flats k⟩ : affineFlatFinset A)) :=
      fun k₁ k₂ hEq ↦ by
        have hs : flats k₁ = flats k₂ := congrArg Subtype.val hEq
        have hmem_eq : ∀ w, (w ∈ flats k₁ ↔ w ∈ flats k₂) := fun w ↦ by rw [hs]
        fin_cases k₁ <;> fin_cases k₂ <;> dsimp only [flats] at hmem_eq
        all_goals first
          | rfl
          | exact absurd ((hmem_eq (twoVec 1 1)).mp hsep11.1) (by simp [hsep11])
          | exact absurd ((hmem_eq (twoVec 1 1)).mpr hsep11.1) (by simp [hsep11])
          | exact absurd ((hmem_eq (twoVec 0 1)).mp hsep01.1) (by simp [hsep01])
          | exact absurd ((hmem_eq (twoVec 0 1)).mpr hsep01.1) (by simp [hsep01])
          | exact absurd ((hmem_eq (twoVec 1 0)).mp hsep10.2.1) (by simp [hsep10])
          | exact absurd ((hmem_eq (twoVec 1 0)).mpr hsep10.2.1) (by simp [hsep10])
          | exact absurd ((hmem_eq (twoVec 1 (-1))).mp hsep1m.2.2.1) (by simp [hsep1m])
          | exact absurd ((hmem_eq (twoVec 1 (-1))).mpr hsep1m.2.2.1) (by simp [hsep1m])
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hcard_set : Fintype.card (AffineFlat A) = (affineFlatFinset A).card := by
    let e : AffineFlat A ≃ affineFlatFinset A :=
      { toFun := fun X ↦ ⟨X.set, X.property⟩
        invFun := fun X ↦ ⟨OrderDual.toDual X.val, X.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [hcard_set]
  exact le_antisymm hle hge

private lemma card_faceOfDim_depTripleX :
    Fintype.card (FaceOfDim (centralInnerArrangement depTripleX)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) = 6 := by
  classical
  let A := centralInnerArrangement depTripleX
  have hnz_A : ∀ i : Fin 3, (A i).1 ≠ 0 :=
    (isNonzeroAffine_def A).mp
      ((isNonzeroAffine_centralInnerArrangement_iff _).mpr depTripleX_ne_zero)
  have hle :
      Fintype.card (FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ≤ 6 := by
    let e : FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ↪
        {b : Fin 3 → Bool //
          ¬ (b 0 = true ∧ b 1 = true ∧ b 2 = false) ∧
          ¬ (b 0 = false ∧ b 1 = false ∧ b 2 = true)} :=
      { toFun := fun F ↦
          ⟨fun i ↦ decide (signOfFace A F.val i = 1), by
            obtain ⟨v, hvF⟩ := F.val.property.1
            have hs := signOfFace_eq_signVector hvF
            obtain ⟨h0v, h1v, h2v⟩ := eval_depTripleX v
            refine ⟨?_, ?_⟩
            · rintro ⟨h0, h1, h2⟩
              have hv0 : 0 < v 0 := by
                have h0' : signVector A v 0 = 1 := by rw [← congrFun hs 0]; simpa using h0
                rw [signVector_apply, h0v, sign_eq_one_iff] at h0'; exact h0'
              have hv1 : 0 < v 1 := by
                have h1' : signVector A v 1 = 1 := by rw [← congrFun hs 1]; simpa using h1
                rw [signVector_apply, h1v, sign_eq_one_iff] at h1'; exact h1'
              have hv2 : v 0 + v 1 ≤ 0 := by
                have h2' : signVector A v 2 ≠ 1 := by rw [← congrFun hs 2]; simpa using h2
                rw [signVector_apply, h2v] at h2'
                rcases lt_trichotomy (v 0 + v 1) 0 with h | h | h
                · exact h.le
                · exact h.le
                · exact (h2' (sign_pos h)).elim
              linarith
            · rintro ⟨h0, h1, h2⟩
              have hv0 : v 0 ≤ 0 := by
                have h0' : signVector A v 0 ≠ 1 := by rw [← congrFun hs 0]; simpa using h0
                rw [signVector_apply, h0v] at h0'
                rcases lt_trichotomy (v 0) 0 with h | h | h
                · exact h.le
                · exact h.le
                · exact (h0' (sign_pos h)).elim
              have hv1 : v 1 ≤ 0 := by
                have h1' : signVector A v 1 ≠ 1 := by rw [← congrFun hs 1]; simpa using h1
                rw [signVector_apply, h1v] at h1'
                rcases lt_trichotomy (v 1) 0 with h | h | h
                · exact h.le
                · exact h.le
                · exact (h1' (sign_pos h)).elim
              have hv2 : 0 < v 0 + v 1 := by
                have h2' : signVector A v 2 = 1 := by rw [← congrFun hs 2]; simpa using h2
                rw [signVector_apply, h2v, sign_eq_one_iff] at h2'; exact h2'
              linarith⟩
        inj' := fun F₁ F₂ hEq ↦ by
          have hEqB := congrArg Subtype.val hEq
          have hnz : ∀ (F : FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (i : Fin 3),
              signOfFace A F.val i ≠ 0 := fun F i hi ↦ by
            obtain ⟨v, hv⟩ := F.val.property.1
            exact faceOfDim_subset_complement A (fun j ↦ Or.inl (hnz_A j)) F hv i
              (sign_eq_zero_iff.mp ((congrFun (signOfFace_eq_signVector hv).symm i).trans hi))
          have hsEq : signOfFace A F₁.val = signOfFace A F₂.val := by
            funext i
            have hi := congrFun hEqB i
            cases h1 : signOfFace A F₁.val i <;> cases h2 : signOfFace A F₂.val i
            all_goals first
              | rfl
              | exact (hnz F₁ i h1).elim
              | exact (hnz F₂ i h2).elim
              | (simp [h1, h2] at hi)
          exact FaceOfDim.ext (signOfFace_injective A hsEq) }
    calc Fintype.card (FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))
      _ ≤ Fintype.card {b : Fin 3 → Bool //
            ¬ (b 0 = true ∧ b 1 = true ∧ b 2 = false) ∧
            ¬ (b 0 = false ∧ b 1 = false ∧ b 2 = true)} :=
          Fintype.card_le_of_injective e e.injective
      _ = 6 := by decide
  have hge :
      6 ≤ Fintype.card (FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := by
    let coords : Fin 6 → ℝ × ℝ := ![(1, 1), (1, -2), (2, -1), (-1, -1), (-1, 2), (-2, 1)]
    let pts : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun k ↦ twoVec (coords k).1 (coords k).2
    have hpts_comp : ∀ k : Fin 6, ∀ i : Fin 3, eval (A i) (pts k) ≠ 0 := fun k i ↦ by
      dsimp only [A, pts]
      rw [eval_depTripleX_twoVec]
      fin_cases k <;> fin_cases i <;> norm_num [coords]
    let f : Fin 6 → FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := fun k ↦
      ⟨faceAt A (pts k), faceDim_faceAt_of_mem_complement A (hpts_comp k)⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ hEq ↦ by
      have hs := (faceAt_eq_iff A (pts k₁) (pts k₂)).mp (congrArg Subtype.val hEq)
      have h0 := congrFun hs 0
      have h1 := congrFun hs 1
      have h2 := congrFun hs 2
      dsimp only [A, pts] at h0 h1 h2
      simp only [signVector_apply, eval_depTripleX_twoVec] at h0 h1 h2
      fin_cases k₁ <;> fin_cases k₂ <;> simp_all [coords]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  exact le_antisymm hle hge

/-- Negative heredity witness and strict-inequality witness: for `x = [e₀, e₁, e₀ + e₁]` in
`EuclideanSpace ℝ (Fin 2)`, `{0, 1, 2}` is resilient whereas its subset `{0, 1}` is not
resilient (since `x 2 = x 0 + x 1 ∈ span {x 0, x 1}`), and `centralInnerArrangement x` has `5`
affine flats vs `6` regions (`5 ≤ 6`). -/
theorem not_isResilient_subset_fin_two :
    let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := Fin.cases e₀ (Fin.cases e₁ (fun _ ↦ e₀ + e₁))
    let A := centralInnerArrangement x
    IsResilient ℝ x ({0, 1, 2} : Set (Fin 3)) ∧
    ¬ IsResilient ℝ x ({0, 1} : Set (Fin 3)) ∧
    Fintype.card (AffineFlat A) = 5 ∧
    Fintype.card (FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) = 6 ∧
    Nat.card (ConnectedComponents
      {v : EuclideanSpace ℝ (Fin 2) | ∀ i, eval (A i) v ≠ 0}) = 6 := by
  classical
  intro e₀ e₁ x A
  have hres_all : IsResilient ℝ x ({0, 1, 2} : Set (Fin 3)) := by
    intro i hi; exfalso; apply hi; fin_cases i <;> simp
  have hnot_res : ¬ IsResilient ℝ x ({0, 1} : Set (Fin 3)) := by
    intro h
    apply h 2 (by simp)
    change e₀ + e₁ ∈ Submodule.span ℝ (x '' ({0, 1} : Set (Fin 3)))
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
      (Submodule.subset_span ⟨1, by simp, rfl⟩)
  have hflat_card : Fintype.card (AffineFlat A) = 5 := by
    rw [show A = centralInnerArrangement depTripleX from rfl]
    exact card_affineFlat_depTripleX
  have hface_card :
      Fintype.card (FaceOfDim A (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) = 6 := by
    rw [show A = centralInnerArrangement depTripleX from rfl]
    exact card_faceOfDim_depTripleX
  have hnz_A : ∀ i : Fin 3, (A i).1 ≠ 0 :=
    (isNonzeroAffine_def A).mp
      ((isNonzeroAffine_centralInnerArrangement_iff _).mpr depTripleX_ne_zero)
  have hcomp_card :
      Nat.card (ConnectedComponents
        {v : EuclideanSpace ℝ (Fin 2) | ∀ i, eval (A i) v ≠ 0}) = 6 := by
    rw [← Nat.card_congr (faceOfDimEquivConnectedComponents A (fun i ↦ Or.inl (hnz_A i))),
      Nat.card_eq_fintype_card, hface_card]
  exact ⟨hres_all, hnot_res, hflat_card, hface_card, hcomp_card⟩

end Witnesses

end HyperplaneArrangement
