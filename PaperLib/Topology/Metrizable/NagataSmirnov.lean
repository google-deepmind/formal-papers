module

public import PaperLib.Topology.Compactness.Michael
public import PaperLib.Topology.Order.SorgenfreyLine

import Mathlib.Topology.UrysohnsLemma

/-!
# The Nagata–Smirnov Metrization Theorem

This module proves the Nagata–Smirnov metrization theorem under standard Lean axioms: a
topological space $X$ is pseudometrizable if and only if it is regular and admits a
$\sigma$-locally finite topological basis, and $X$ is metrizable if and only if it is $T_3$ and
admits a $\sigma$-locally finite topological basis. Both collection-based
(`TopologicalSpace.IsSigmaLocallyFiniteCollection`) and indexed-family-based
(`IsSigmaLocallyFinite`) sufficiency criteria are provided, together with domain-authentic
positive, negative, and hypothesis-sharpness witnesses on $\mathbb{R}$, discrete $\mathbb{Z}$ (and
general discrete spaces), the Sorgenfrey line (`TopologicalSpace.SorgenfreyLine`), the three-point
overlapping open-pair space (`TopologicalSpace.ThreePointOverlap`), and the indiscrete two-point
space `(Bool, ⊤)`.

## Main declarations

- `IsSigmaLocallyFinite.isSigmaLocallyFiniteCollection_range`:
  the range of a $\sigma$-locally finite indexed family $b : \iota \to \mathrm{Set}\,X$ is a
  $\sigma$-locally finite collection.
- `TopologicalSpace.pseudoMetrizableSpace_of_regularSpace_isSigmaLocallyFiniteCollection_basis`,
  `TopologicalSpace.pseudoMetrizableSpace_of_regularSpace_isSigmaLocallyFinite_basis`:
  Nagata–Smirnov sufficiency on regular spaces (`PseudoMetrizableSpace`).
- `TopologicalSpace.metrizableSpace_of_t3Space_isSigmaLocallyFiniteCollection_basis`,
  `TopologicalSpace.metrizableSpace_of_t3Space_isSigmaLocallyFinite_basis`:
  Nagata–Smirnov sufficiency on $T_3$ spaces (`MetrizableSpace`).
- `pseudoMetrizableSpace_iff_regularSpace_and_exists_isSigmaLocallyFiniteCollection_basis`,
  `pseudoMetrizableSpace_iff_exists_isSigmaLocallyFiniteCollection_basis`,
  `metrizableSpace_iff_t3Space_and_exists_isSigmaLocallyFiniteCollection_basis`,
  `metrizableSpace_iff_exists_isSigmaLocallyFiniteCollection_basis`
  (in `namespace TopologicalSpace`):
  full Nagata–Smirnov characterizations of pseudometrizable and metrizable spaces.
- `TopologicalSpace.t3Space_sorgenfreyLine`,
  `TopologicalSpace.not_exists_isTopologicalBasis_isSigmaLocallyFiniteCollection_sorgenfreyLine`,
  `TopologicalSpace.not_isSigmaLocallyFiniteCollection_sorgenfreyBasis`,
  `TopologicalSpace.exists_t3Space_not_exists_isSigmaLocallyFiniteCollection_basis`:
  negative and basis-sharpness witnesses on `TopologicalSpace.SorgenfreyLine`.
- `TopologicalSpace.isTopologicalBasis_open_threePointOverlap`,
  `TopologicalSpace.isSigmaLocallyFiniteCollection_open_threePointOverlap`,
  `TopologicalSpace.not_pseudoMetrizableSpace_threePointOverlap`:
  regularity-sharpness witnesses on `TopologicalSpace.ThreePointOverlap`.
- `TopologicalSpace.isTopologicalBasis_singleton_univ_top_bool`,
  `TopologicalSpace.isSigmaLocallyFiniteCollection_singleton_univ_top_bool`,
  `TopologicalSpace.regularSpace_top_bool`,
  `TopologicalSpace.pseudoMetrizableSpace_top_bool`,
  `TopologicalSpace.not_t0Space_top_bool`,
  `TopologicalSpace.not_t3Space_top_bool`,
  `TopologicalSpace.not_metrizableSpace_top_bool`,
  `TopologicalSpace.exists_regularSpace_isSigmaLocallyFiniteCollection_basis_not_metrizableSpace`:
  $T_0$/$T_3$-sharpness witnesses on the indiscrete two-point space `(Bool, ⊤)`.
- `TopologicalSpace.metrizableSpace_real`,
  `TopologicalSpace.locallyFinite_singleton_of_discreteTopology`,
  `TopologicalSpace.isTopologicalBasis_range_singleton_of_discreteTopology`,
  `TopologicalSpace.isSigmaLocallyFiniteCollection_range_singleton_of_discreteTopology`,
  `TopologicalSpace.isTopologicalBasis_range_singleton_int`,
  `TopologicalSpace.isSigmaLocallyFiniteCollection_range_singleton_int`,
  `TopologicalSpace.metrizableSpace_int`:
  positive witnesses on Euclidean $\mathbb{R}$, general discrete spaces, and discrete $\mathbb{Z}$.

## References

* Tom Richmond, Eliza Wajch, *A quasi-metrization theorem for hybrid topologies on the real
  line*, arXiv:2307.16056 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology

/-- For any $\sigma$-locally finite indexed family $b : \iota \to \mathrm{Set}\,X$ in a topological
space $X$, its range $\mathrm{range}\,b \subseteq \mathcal{P}(X)$ is a $\sigma$-locally finite
collection. -/
theorem IsSigmaLocallyFinite.isSigmaLocallyFiniteCollection_range
    {X : Type*} [TopologicalSpace X] {ι : Type*} {b : ι → Set X}
    (hb : IsSigmaLocallyFinite b) :
    TopologicalSpace.IsSigmaLocallyFiniteCollection (Set.range b) := by
  obtain ⟨S, hScov, hSlf⟩ := isSigmaLocallyFinite_iff.mp hb
  refine TopologicalSpace.isSigmaLocallyFiniteCollection_iff.mpr
    ⟨fun n ↦ b '' S n, ?_, fun n ↦ ⟨image_subset_range b (S n), ?_⟩⟩
  · rw [← image_iUnion, hScov, image_univ]
  · let ψ : S n → b '' S n := fun i ↦ ⟨b i.val, mem_image_of_mem b i.property⟩
    have hψ : Surjective ψ := by
      rintro ⟨_, i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    exact LocallyFinite.of_comp_surjective hψ (hSlf n)

namespace TopologicalSpace

section PrivatePseudometricHelpers

private lemma abs_sub_le_one_of_mem_Icc {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : |u - v| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by linarith [hu.1, hu.2, hv.1, hv.2], by linarith [hu.1, hu.2, hv.1, hv.2]⟩

private lemma one_div_two_pow_le_one (k : ℕ) : (1 / (2 : ℝ) ^ k) ≤ 1 := by
  rw [one_div]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

section PureMetricAlgebra

variable {X : Type*}

private noncomputable def seqSupDist (D : ℕ → X → X → ℝ) (x y : X) : ℝ :=
  ⨆ k : ℕ, (1 / (2 : ℝ) ^ k) * D k x y

private lemma seqSupDist_bddAbove {D : ℕ → X → X → ℝ}
    (hD_le_one : ∀ k x y, D k x y ≤ 1) (x y : X) :
    BddAbove (Set.range fun k : ℕ ↦ (1 / (2 : ℝ) ^ k) * D k x y) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (mul_le_of_le_one_right (by positivity) (hD_le_one k x y)).trans
    (one_div_two_pow_le_one k)

private lemma seqSupDist_self {D : ℕ → X → X → ℝ} (hD_self : ∀ k x, D k x x = 0) (x : X) :
    seqSupDist D x x = 0 := by
  simp [seqSupDist, hD_self]

private lemma seqSupDist_comm {D : ℕ → X → X → ℝ}
    (hD_comm : ∀ k x y, D k x y = D k y x) (x y : X) :
    seqSupDist D x y = seqSupDist D y x := by
  simp only [seqSupDist, hD_comm]

private lemma seqSupDist_triangle {D : ℕ → X → X → ℝ}
    (hD_le_one : ∀ k x y, D k x y ≤ 1)
    (hD_tri : ∀ k x y z, D k x z ≤ D k x y + D k y z) (x y z : X) :
    seqSupDist D x z ≤ seqSupDist D x y + seqSupDist D y z := by
  refine ciSup_le fun k ↦ ?_
  calc
    (1 / (2 : ℝ) ^ k) * D k x z ≤ (1 / (2 : ℝ) ^ k) * (D k x y + D k y z) :=
      mul_le_mul_of_nonneg_left (hD_tri k x y z) (by positivity)
    _ = (1 / (2 : ℝ) ^ k) * D k x y + (1 / (2 : ℝ) ^ k) * D k y z := mul_add _ _ _
    _ ≤ seqSupDist D x y + seqSupDist D y z :=
      add_le_add (le_ciSup (seqSupDist_bddAbove hD_le_one x y) k)
        (le_ciSup (seqSupDist_bddAbove hD_le_one y z) k)

private lemma le_seqSupDist {D : ℕ → X → X → ℝ} (hD_le_one : ∀ k x y, D k x y ≤ 1)
    (k : ℕ) (x y : X) :
    (1 / (2 : ℝ) ^ k) * D k x y ≤ seqSupDist D x y :=
  le_ciSup (seqSupDist_bddAbove hD_le_one x y) k

end PureMetricAlgebra

variable {X : Type*} [TopologicalSpace X]

private noncomputable def sliceDist {α : Type*} (φ : α → C(X, ℝ)) (x y : X) : ℝ := by
  classical
  exact if _ : Nonempty α then ⨆ a : α, |φ a x - φ a y| else 0

private lemma sliceDist_bddAbove {α : Type*} {φ : α → C(X, ℝ)}
    (hφIcc : ∀ (a : α) (x : X), φ a x ∈ Icc (0 : ℝ) 1) (x y : X) :
    BddAbove (Set.range fun a : α ↦ |φ a x - φ a y|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact abs_sub_le_one_of_mem_Icc (hφIcc a x) (hφIcc a y)

private lemma sliceDist_nonneg {α : Type*} {φ : α → C(X, ℝ)}
    (hφIcc : ∀ (a : α) (x : X), φ a x ∈ Icc (0 : ℝ) 1) (x y : X) :
    0 ≤ sliceDist φ x y := by
  unfold sliceDist
  split_ifs with hne
  · obtain ⟨a₀⟩ := hne
    exact (abs_nonneg _).trans (le_ciSup (sliceDist_bddAbove hφIcc x y) a₀)
  · exact le_rfl

private lemma sliceDist_le_one {α : Type*} {φ : α → C(X, ℝ)}
    (hφIcc : ∀ (a : α) (x : X), φ a x ∈ Icc (0 : ℝ) 1) (x y : X) :
    sliceDist φ x y ≤ 1 := by
  unfold sliceDist
  split_ifs with hne
  · exact ciSup_le fun a ↦ abs_sub_le_one_of_mem_Icc (hφIcc a x) (hφIcc a y)
  · exact zero_le_one

private lemma sliceDist_self {α : Type*} (φ : α → C(X, ℝ)) (x : X) :
    sliceDist φ x x = 0 := by
  unfold sliceDist
  split_ifs with hne <;> simp

private lemma sliceDist_comm {α : Type*} (φ : α → C(X, ℝ)) (x y : X) :
    sliceDist φ x y = sliceDist φ y x := by
  unfold sliceDist
  split_ifs with hne
  · congr 1
    funext a
    exact abs_sub_comm (φ a x) (φ a y)
  · rfl

private lemma sliceDist_triangle {α : Type*} {φ : α → C(X, ℝ)}
    (hφIcc : ∀ (a : α) (x : X), φ a x ∈ Icc (0 : ℝ) 1) (x y z : X) :
    sliceDist φ x z ≤ sliceDist φ x y + sliceDist φ y z := by
  unfold sliceDist
  split_ifs with hne
  · refine ciSup_le fun a ↦ (abs_sub_le (φ a x) (φ a y) (φ a z)).trans ?_
    exact add_le_add (le_ciSup (sliceDist_bddAbove hφIcc x y) a)
      (le_ciSup (sliceDist_bddAbove hφIcc y z) a)
  · simp

private lemma le_sliceDist {α : Type*} {φ : α → C(X, ℝ)}
    (hφIcc : ∀ (a : α) (x : X), φ a x ∈ Icc (0 : ℝ) 1) (a : α) (x y : X) :
    |φ a x - φ a y| ≤ sliceDist φ x y := by
  have hne : Nonempty α := ⟨a⟩
  unfold sliceDist
  split_ifs
  exact le_ciSup (sliceDist_bddAbove hφIcc x y) a

private lemma eventually_sliceDist_le {α : Type*} {g : α → Set X} {φ : α → C(X, ℝ)}
    (hg : LocallyFinite g) (hφ0 : ∀ a : α, EqOn (φ a) 0 (g a)ᶜ)
    (x₀ : X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x₀, sliceDist φ x₀ y ≤ δ := by
  obtain ⟨O, hO, hOfin⟩ := hg x₀
  have hx₀O : x₀ ∈ O := mem_of_mem_nhds hO
  have hfin_ev : ∀ᶠ y in 𝓝 x₀, ∀ a ∈ {a : α | (g a ∩ O).Nonempty}, |φ a x₀ - φ a y| ≤ δ := by
    refine (eventually_all_finite hOfin).mpr fun a _ ↦ ?_
    have hcont : ContinuousAt (fun y ↦ |φ a x₀ - φ a y|) x₀ := by fun_prop
    exact hcont (Iic_mem_nhds (by simpa using hδ))
  refine ((eventually_mem_set.mpr hO).and hfin_ev).mono fun y ⟨hyO, hyfin⟩ ↦ ?_
  unfold sliceDist
  split_ifs with hne
  · refine ciSup_le fun a ↦ ?_
    by_cases ha : (g a ∩ O).Nonempty
    · exact hyfin a ha
    · have hx₀c : x₀ ∈ (g a)ᶜ := fun hx₀g ↦ ha ⟨x₀, hx₀g, hx₀O⟩
      have hyc : y ∈ (g a)ᶜ := fun hyg ↦ ha ⟨y, hyg, hyO⟩
      rw [hφ0 a hx₀c, hφ0 a hyc, Pi.zero_apply, Pi.zero_apply, sub_self, abs_zero]
      exact hδ.le
  · exact hδ.le

private lemma eventually_seqSupDist_lt {D : ℕ → X → X → ℝ}
    (hD_nonneg : ∀ k x y, 0 ≤ D k x y) (hD_le_one : ∀ k x y, D k x y ≤ 1)
    (hD_ev : ∀ k (x₀ : X) {δ : ℝ}, 0 < δ → ∀ᶠ y in 𝓝 x₀, D k x₀ y ≤ δ)
    (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x₀, seqSupDist D x₀ y < ε := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div_pow] at hK
  have hfin_ev : ∀ᶠ y in 𝓝 x₀, ∀ k ∈ {k : ℕ | k < K}, D k x₀ y ≤ ε / 2 :=
    (eventually_all_finite (finite_lt_nat K)).mpr fun k _ ↦ hD_ev k x₀ (half_pos hε)
  refine hfin_ev.mono fun y hy ↦ lt_of_le_of_lt ?_ (half_lt_self hε)
  refine ciSup_le fun k ↦ ?_
  rcases lt_or_ge k K with hk | hk
  · calc
      (1 / (2 : ℝ) ^ k) * D k x₀ y ≤ 1 * (ε / 2) :=
        mul_le_mul (one_div_two_pow_le_one k) (hy k hk) (hD_nonneg k x₀ y) zero_le_one
      _ = ε / 2 := one_mul _
  · have hpow : (1 / (2 : ℝ) ^ k) ≤ 1 / (2 : ℝ) ^ K :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
    exact (mul_le_of_le_one_right (by positivity) (hD_le_one k x₀ y)).trans (hpow.trans hK.le)

end PrivatePseudometricHelpers

section Sufficiency

/-! ### Nagata–Smirnov sufficiency -/

/-- **Nagata–Smirnov Metrization Theorem (sufficiency on regular spaces)**: every regular
topological space $X$ admitting a $\sigma$-locally finite topological basis collection
$\mathcal{B} \subseteq \mathcal{P}(X)$ is pseudometrizable. -/
theorem pseudoMetrizableSpace_of_regularSpace_isSigmaLocallyFiniteCollection_basis
    {X : Type*} [TopologicalSpace X] [RegularSpace X] {B : Set (Set X)}
    (hB : IsTopologicalBasis B) (hBslf : IsSigmaLocallyFiniteCollection B) :
    PseudoMetrizableSpace X := by
  have : NormalSpace X := normalSpace_of_regularSpace_isSigmaLocallyFinite_basis hB hBslf
  obtain ⟨F, hFcov, hF⟩ := isSigmaLocallyFiniteCollection_iff.mp hBslf
  have hFm_sub : ∀ m, F m ⊆ B := fun m ↦ (hF m).1
  have hFm_lf : ∀ m, LocallyFinite (fun U : F m ↦ (U : Set X)) := fun m ↦ (hF m).2
  let V : ∀ (m : ℕ), ℕ → F m → Set X := fun m n U ↦
    ⋃ (W : {W : F n // closure (W : Set X) ⊆ (U : Set X)}), (W.val : Set X)
  have hV_cl_sub : ∀ m n (U : F m), closure (V m n U) ⊆ (U : Set X) := fun m n U ↦ by
    have hlf : LocallyFinite
        (fun W : {W : F n // closure (W : Set X) ⊆ (U : Set X)} ↦ (W.val : Set X)) :=
      (hFm_lf n).comp_injective Subtype.val_injective
    rw [hlf.closure_iUnion]
    exact iUnion_subset fun W ↦ W.property
  have hex_f : ∀ (m n : ℕ) (U : F m), ∃ φ : C(X, ℝ),
      EqOn φ 0 (U : Set X)ᶜ ∧ EqOn φ 1 (closure (V m n U)) ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
    intro m n U
    refine exists_continuous_zero_one_of_isClosed (hB.isOpen (hFm_sub m U.property)).isClosed_compl
      isClosed_closure ?_
    exact disjoint_left.mpr fun x hxc hxcl ↦ hxc (hV_cl_sub m n U hxcl)
  choose f hf0 hf1 hfIcc using hex_f
  let D : ℕ → X → X → ℝ := fun k ↦ sliceDist (f (Nat.unpair k).1 (Nat.unpair k).2)
  have hD_nonneg : ∀ k x y, 0 ≤ D k x y :=
    fun k ↦ sliceDist_nonneg (hfIcc (Nat.unpair k).1 (Nat.unpair k).2)
  have hD_le_one : ∀ k x y, D k x y ≤ 1 :=
    fun k ↦ sliceDist_le_one (hfIcc (Nat.unpair k).1 (Nat.unpair k).2)
  have hD_ev : ∀ k (x₀ : X) {δ : ℝ}, 0 < δ → ∀ᶠ y in 𝓝 x₀, D k x₀ y ≤ δ :=
    fun k _ _ hδ ↦ eventually_sliceDist_le (hFm_lf (Nat.unpair k).1)
      (hf0 (Nat.unpair k).1 (Nat.unpair k).2) _ hδ
  let P : PseudoMetricSpace X :=
    PseudoMetricSpace.ofDistTopology (seqSupDist D)
      (seqSupDist_self fun k ↦ sliceDist_self _)
      (seqSupDist_comm fun k ↦ sliceDist_comm _)
      (seqSupDist_triangle hD_le_one fun k ↦
        sliceDist_triangle (hfIcc (Nat.unpair k).1 (Nat.unpair k).2))
      fun s ↦ ⟨fun hs x₀ hx₀s ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.mpr fun x₀ hx₀s ↦ ?_⟩
  · exact @PseudoEMetricSpace.pseudoMetrizableSpace X P.toPseudoEMetricSpace
  · obtain ⟨U₀, hU₀B, hx₀U, hU₀s⟩ := hB.exists_subset_of_mem_open hx₀s hs
    obtain ⟨m, hU₀m⟩ := mem_iUnion.mp (hFcov.symm ▸ hU₀B)
    let U : F m := ⟨U₀, hU₀m⟩
    obtain ⟨H, ⟨hx₀H, hHo⟩, hclH⟩ :=
      (hasBasis_opens_closure x₀).mem_iff.mp ((hB.isOpen hU₀B).mem_nhds hx₀U)
    obtain ⟨W₀, hW₀B, hx₀W, hW₀H⟩ := hB.exists_subset_of_mem_open hx₀H hHo
    obtain ⟨n, hW₀n⟩ := mem_iUnion.mp (hFcov.symm ▸ hW₀B)
    have hclW : closure W₀ ⊆ U₀ := (closure_mono hW₀H).trans hclH
    have hx₀V : x₀ ∈ V m n U := mem_iUnion.mpr ⟨⟨⟨W₀, hW₀n⟩, hclW⟩, hx₀W⟩
    have hfx₀ : f m n U x₀ = 1 := hf1 m n U (subset_closure hx₀V)
    let k := Nat.pair m n
    refine ⟨1 / (2 : ℝ) ^ k, by positivity, fun y hy ↦ ?_⟩
    by_contra hys
    have hyU : y ∈ U₀ᶜ := fun hyU₀ ↦ hys (hU₀s hyU₀)
    have hfy : f m n U y = 0 := hf0 m n U hyU
    have h1 : (1 : ℝ) ≤ sliceDist (f m n) x₀ y := by
      have habs : |f m n U x₀ - f m n U y| = 1 := by rw [hfx₀, hfy, sub_zero, abs_one]
      exact habs ▸ le_sliceDist (hfIcc m n) U x₀ y
    have hD_ge : (1 : ℝ) ≤ D k x₀ y := by
      dsimp only [D, k]
      rw [Nat.unpair_pair]
      exact h1
    have hd_ge : 1 / (2 : ℝ) ^ k ≤ seqSupDist D x₀ y := by
      calc
        1 / (2 : ℝ) ^ k = (1 / (2 : ℝ) ^ k) * 1 := (mul_one _).symm
        _ ≤ (1 / (2 : ℝ) ^ k) * D k x₀ y :=
          mul_le_mul_of_nonneg_left hD_ge (by positivity)
        _ ≤ seqSupDist D x₀ y := le_seqSupDist hD_le_one k x₀ y
    exact not_lt_of_ge hd_ge hy
  · obtain ⟨ε, hε, hball⟩ := h x₀ hx₀s
    exact (eventually_seqSupDist_lt hD_nonneg hD_le_one hD_ev x₀ hε).mono hball

/-- **Nagata–Smirnov Metrization Theorem (indexed-family sufficiency on regular spaces)**: every
regular topological space $X$ admitting a $\sigma$-locally finite indexed family
$b : \iota \to \mathrm{Set}\,X$ whose range is a topological basis is pseudometrizable. -/
theorem pseudoMetrizableSpace_of_regularSpace_isSigmaLocallyFinite_basis
    {X : Type*} [TopologicalSpace X] [RegularSpace X] {ι : Type*} {b : ι → Set X}
    (hb : IsTopologicalBasis (Set.range b)) (hsl : IsSigmaLocallyFinite b) :
    PseudoMetrizableSpace X :=
  pseudoMetrizableSpace_of_regularSpace_isSigmaLocallyFiniteCollection_basis hb
    hsl.isSigmaLocallyFiniteCollection_range

/-- **Nagata–Smirnov Metrization Theorem (sufficiency on $T_3$ spaces)**: every $T_3$ topological
space $X$ admitting a $\sigma$-locally finite topological basis collection
$\mathcal{B} \subseteq \mathcal{P}(X)$ is metrizable. -/
theorem metrizableSpace_of_t3Space_isSigmaLocallyFiniteCollection_basis
    {X : Type*} [TopologicalSpace X] [T3Space X] {B : Set (Set X)}
    (hB : IsTopologicalBasis B) (hBslf : IsSigmaLocallyFiniteCollection B) :
    MetrizableSpace X := by
  have : PseudoMetrizableSpace X :=
    pseudoMetrizableSpace_of_regularSpace_isSigmaLocallyFiniteCollection_basis hB hBslf
  infer_instance

/-- **Nagata–Smirnov Metrization Theorem (indexed-family sufficiency on $T_3$ spaces)**: every
$T_3$ topological space $X$ admitting a $\sigma$-locally finite indexed family
$b : \iota \to \mathrm{Set}\,X$ whose range is a topological basis is metrizable. -/
theorem metrizableSpace_of_t3Space_isSigmaLocallyFinite_basis
    {X : Type*} [TopologicalSpace X] [T3Space X] {ι : Type*} {b : ι → Set X}
    (hb : IsTopologicalBasis (Set.range b)) (hsl : IsSigmaLocallyFinite b) :
    MetrizableSpace X :=
  metrizableSpace_of_t3Space_isSigmaLocallyFiniteCollection_basis hb
    hsl.isSigmaLocallyFiniteCollection_range

end Sufficiency

section Characterizations

/-! ### Full Nagata–Smirnov characterizations -/

/-- **Nagata–Smirnov Characterization of Pseudometrizability**: a topological space $X$ is
pseudometrizable if and only if $X$ is regular and admits a $\sigma$-locally finite topological
basis. -/
theorem pseudoMetrizableSpace_iff_regularSpace_and_exists_isSigmaLocallyFiniteCollection_basis
    (X : Type*) [TopologicalSpace X] :
    PseudoMetrizableSpace X ↔
      RegularSpace X ∧
        ∃ B : Set (Set X), IsTopologicalBasis B ∧ IsSigmaLocallyFiniteCollection B := by
  refine ⟨fun _ ↦ ⟨inferInstance, exists_isTopologicalBasis_isSigmaLocallyFiniteCollection X⟩, ?_⟩
  rintro ⟨_, B, hB, hBslf⟩
  exact pseudoMetrizableSpace_of_regularSpace_isSigmaLocallyFiniteCollection_basis hB hBslf

/-- On a regular topological space $X$, pseudometrizability is equivalent to the existence of a
$\sigma$-locally finite topological basis. -/
theorem pseudoMetrizableSpace_iff_exists_isSigmaLocallyFiniteCollection_basis
    (X : Type*) [TopologicalSpace X] [RegularSpace X] :
    PseudoMetrizableSpace X ↔
      ∃ B : Set (Set X), IsTopologicalBasis B ∧ IsSigmaLocallyFiniteCollection B := by
  rw [pseudoMetrizableSpace_iff_regularSpace_and_exists_isSigmaLocallyFiniteCollection_basis]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨‹RegularSpace X›, h⟩⟩

/-- **Nagata–Smirnov Metrization Theorem**: a topological space $X$ is metrizable if and only if
$X$ is a $T_3$ space and admits a $\sigma$-locally finite topological basis. -/
theorem metrizableSpace_iff_t3Space_and_exists_isSigmaLocallyFiniteCollection_basis
    (X : Type*) [TopologicalSpace X] :
    MetrizableSpace X ↔
      T3Space X ∧
        ∃ B : Set (Set X), IsTopologicalBasis B ∧ IsSigmaLocallyFiniteCollection B := by
  refine ⟨fun _ ↦ ⟨inferInstance, exists_isTopologicalBasis_isSigmaLocallyFiniteCollection X⟩, ?_⟩
  rintro ⟨_, B, hB, hBslf⟩
  exact metrizableSpace_of_t3Space_isSigmaLocallyFiniteCollection_basis hB hBslf

/-- On a $T_3$ topological space $X$, metrizability is equivalent to the existence of a
$\sigma$-locally finite topological basis. -/
theorem metrizableSpace_iff_exists_isSigmaLocallyFiniteCollection_basis
    (X : Type*) [TopologicalSpace X] [T3Space X] :
    MetrizableSpace X ↔
      ∃ B : Set (Set X), IsTopologicalBasis B ∧ IsSigmaLocallyFiniteCollection B := by
  rw [metrizableSpace_iff_t3Space_and_exists_isSigmaLocallyFiniteCollection_basis]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨‹T3Space X›, h⟩⟩

end Characterizations

section Witnesses

/-! ### Domain-authentic positive, negative, and sharpness witnesses
-/

/-- The Sorgenfrey line `TopologicalSpace.SorgenfreyLine` is a $T_3$ space. -/
theorem t3Space_sorgenfreyLine : T3Space SorgenfreyLine :=
  inferInstance

/-- Negative witness on `TopologicalSpace.SorgenfreyLine`: although the Sorgenfrey line is $T_3$,
first-countable, separable, and Tychonoff, it admits no $\sigma$-locally finite topological
basis. -/
theorem not_exists_isTopologicalBasis_isSigmaLocallyFiniteCollection_sorgenfreyLine :
    ¬ ∃ B : Set (Set SorgenfreyLine),
        IsTopologicalBasis B ∧ IsSigmaLocallyFiniteCollection B := by
  rintro ⟨B, hB, hBslf⟩
  exact SorgenfreyLine.not_metrizableSpace
    (metrizableSpace_of_t3Space_isSigmaLocallyFiniteCollection_basis hB hBslf)

/-- The canonical half-open interval basis `TopologicalSpace.SorgenfreyLine.sorgenfreyBasis` of
`TopologicalSpace.SorgenfreyLine` is not $\sigma$-locally finite. -/
theorem not_isSigmaLocallyFiniteCollection_sorgenfreyBasis :
    ¬ IsSigmaLocallyFiniteCollection SorgenfreyLine.sorgenfreyBasis :=
  fun h ↦ not_exists_isTopologicalBasis_isSigmaLocallyFiniteCollection_sorgenfreyLine
    ⟨SorgenfreyLine.sorgenfreyBasis, SorgenfreyLine.isTopologicalBasis_sorgenfreyBasis, h⟩

/-- Sharpness of the $\sigma$-locally finite basis hypothesis: there exists a nontrivial
first-countable, separable $T_3$ topological space admitting no $\sigma$-locally finite
topological basis. -/
theorem exists_t3Space_not_exists_isSigmaLocallyFiniteCollection_basis :
    ∃ (X : Type) (tX : TopologicalSpace X),
      Nontrivial X ∧ @T3Space X tX ∧ @FirstCountableTopology X tX ∧ @SeparableSpace X tX ∧
        ¬ ∃ B : Set (Set X),
          @IsTopologicalBasis X tX B ∧ @IsSigmaLocallyFiniteCollection X tX B :=
  ⟨SorgenfreyLine, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_exists_isTopologicalBasis_isSigmaLocallyFiniteCollection_sorgenfreyLine⟩

/-- The collection of all open subsets of `TopologicalSpace.ThreePointOverlap` is a topological
basis. -/
theorem isTopologicalBasis_open_threePointOverlap :
    IsTopologicalBasis {U : Set ThreePointOverlap | IsOpen U} :=
  isTopologicalBasis_opens

/-- Being a collection of subsets of a finite space, the open-set basis of
`TopologicalSpace.ThreePointOverlap` is $\sigma$-locally finite. -/
theorem isSigmaLocallyFiniteCollection_open_threePointOverlap :
    IsSigmaLocallyFiniteCollection {U : Set ThreePointOverlap | IsOpen U} :=
  IsSigmaLocallyFiniteCollection.of_countable (toFinite _).countable

/-- Sharpness of `RegularSpace` in Nagata–Smirnov sufficiency: `TopologicalSpace.ThreePointOverlap`
admits a $\sigma$-locally finite topological basis yet is not pseudometrizable because it fails to
be regular. -/
theorem not_pseudoMetrizableSpace_threePointOverlap :
    ¬ PseudoMetrizableSpace ThreePointOverlap :=
  fun h ↦ not_regularSpace_threePointOverlap (@PseudoMetrizableSpace.regularSpace _ _ h)

/-- On `(Bool, ⊤)` (the indiscrete two-point space), `{Set.univ}` is a topological basis. -/
theorem isTopologicalBasis_singleton_univ_top_bool :
    @IsTopologicalBasis Bool ⊤ {Set.univ} := by
  refine @IsTopologicalBasis.mk Bool ⊤ {Set.univ} ?_ (sUnion_singleton Set.univ) ?_
  · rintro _ rfl _ rfl _ _
    exact ⟨Set.univ, mem_singleton Set.univ, trivial, by simp⟩
  · refine le_antisymm (le_generateFrom fun s hs ↦ ?_) le_top
    rw [mem_singleton_iff.mp hs]
    exact @isOpen_univ Bool ⊤

/-- On `(Bool, ⊤)`, the singleton basis `{Set.univ}` is $\sigma$-locally finite. -/
theorem isSigmaLocallyFiniteCollection_singleton_univ_top_bool :
    @IsSigmaLocallyFiniteCollection Bool ⊤ {Set.univ} :=
  @IsSigmaLocallyFiniteCollection.of_countable Bool ⊤ {Set.univ} (countable_singleton Set.univ)

/-- The indiscrete two-point space `(Bool, ⊤)` is regular. -/
theorem regularSpace_top_bool : @RegularSpace Bool ⊤ := by
  refine @RegularSpace.mk Bool ⊤ fun {s a} hs ha ↦ ?_
  rcases (@IndiscreteTopology.isOpen_iff Bool ⊤ inferInstance sᶜ).mp hs.isOpen_compl with hc | hc
  · exact absurd (compl_empty_iff.mp hc ▸ mem_univ a) ha
  · rw [compl_univ_iff.mp hc, @nhdsSet_empty Bool ⊤]
    exact disjoint_bot_left

/-- The indiscrete two-point space `(Bool, ⊤)` is pseudometrizable, deduced from regularity and
its $\sigma$-locally finite basis `{Set.univ}` via Nagata–Smirnov sufficiency. -/
theorem pseudoMetrizableSpace_top_bool : @PseudoMetrizableSpace Bool ⊤ :=
  @pseudoMetrizableSpace_of_regularSpace_isSigmaLocallyFiniteCollection_basis Bool ⊤
    regularSpace_top_bool {Set.univ}
    isTopologicalBasis_singleton_univ_top_bool
    isSigmaLocallyFiniteCollection_singleton_univ_top_bool

/-- The indiscrete two-point space `(Bool, ⊤)` is not $T_0$. -/
theorem not_t0Space_top_bool : ¬ @T0Space Bool ⊤ := by
  intro ht0
  have hinsep : @Inseparable Bool ⊤ true false := by
    rw [@inseparable_iff_forall_isOpen Bool ⊤]
    intro u hu
    rcases (@IndiscreteTopology.isOpen_iff Bool ⊤ inferInstance u).mp hu with rfl | rfl <;> simp
  exact Bool.noConfusion (@Inseparable.eq Bool ⊤ ht0 true false hinsep)

/-- The indiscrete two-point space `(Bool, ⊤)` is not $T_3$. -/
theorem not_t3Space_top_bool : ¬ @T3Space Bool ⊤ :=
  fun h ↦ not_t0Space_top_bool (@T3Space.toT0Space Bool ⊤ h)

/-- The indiscrete two-point space `(Bool, ⊤)` is not metrizable. -/
theorem not_metrizableSpace_top_bool : ¬ @MetrizableSpace Bool ⊤ :=
  fun h ↦ not_t0Space_top_bool (@MetrizableSpace.toT0Space Bool ⊤ h)

/-- Sharpness of $T_0$/$T_3$ separation versus `RegularSpace`: there exists a nontrivial regular,
pseudometrizable space admitting a $\sigma$-locally finite topological basis that is neither $T_3$
nor metrizable. -/
theorem exists_regularSpace_isSigmaLocallyFiniteCollection_basis_not_metrizableSpace :
    ∃ (X : Type) (tX : TopologicalSpace X) (B : Set (Set X)),
      Nontrivial X ∧ @RegularSpace X tX ∧ @IsTopologicalBasis X tX B ∧
        @IsSigmaLocallyFiniteCollection X tX B ∧ @PseudoMetrizableSpace X tX ∧
        ¬ @T3Space X tX ∧ ¬ @MetrizableSpace X tX :=
  ⟨Bool, ⊤, {Set.univ}, inferInstance, regularSpace_top_bool,
    isTopologicalBasis_singleton_univ_top_bool,
    isSigmaLocallyFiniteCollection_singleton_univ_top_bool,
    pseudoMetrizableSpace_top_bool, not_t3Space_top_bool, not_metrizableSpace_top_bool⟩

/-- Positive witness on $\mathbb{R}$: the Euclidean real line is metrizable, deduced via
Nagata–Smirnov sufficiency from `T3Space ℝ` and its $\sigma$-locally finite basis
`TopologicalSpace.countableBasis ℝ`. -/
theorem metrizableSpace_real : MetrizableSpace ℝ :=
  metrizableSpace_of_t3Space_isSigmaLocallyFiniteCollection_basis
    (isBasis_countableBasis ℝ) isSigmaLocallyFiniteCollection_countableBasis_real

/-- In any discrete topological space $X$, the indexed singleton family $x \mapsto \{x\}$ is
locally finite. -/
theorem locallyFinite_singleton_of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] :
    LocallyFinite (fun x : X ↦ ({x} : Set X)) := by
  intro x₀
  refine ⟨{x₀}, (isOpen_discrete ({x₀} : Set X)).mem_nhds (mem_singleton x₀), ?_⟩
  refine (finite_singleton x₀).subset fun x ⟨y, hyx, hyx₀⟩ ↦ ?_
  rw [mem_singleton_iff] at hyx hyx₀ ⊢
  exact hyx.symm.trans hyx₀

/-- In any discrete topological space $X$, the collection of all singletons
$\{\{x\} \mid x \in X\}$ is a topological basis. -/
theorem isTopologicalBasis_range_singleton_of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] :
    IsTopologicalBasis (Set.range fun x : X ↦ ({x} : Set X)) := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ _ ↦ isOpen_discrete _) fun x U hxU _ ↦ ?_
  exact ⟨{x}, ⟨x, rfl⟩, mem_singleton x, singleton_subset_iff.mpr hxU⟩

/-- In any discrete topological space $X$ (regardless of cardinality), the singleton basis
$\{\{x\} \mid x \in X\}$ is $\sigma$-locally finite. -/
theorem isSigmaLocallyFiniteCollection_range_singleton_of_discreteTopology (X : Type*)
    [TopologicalSpace X] [DiscreteTopology X] :
    IsSigmaLocallyFiniteCollection (Set.range fun x : X ↦ ({x} : Set X)) :=
  (locallyFinite_singleton_of_discreteTopology X).isSigmaLocallyFinite
    |>.isSigmaLocallyFiniteCollection_range

/-- Positive witness on discrete $\mathbb{Z}$: the collection of singletons $\{\{n\} \mid n \in
\mathbb{Z}\}$ is a topological basis of $\mathbb{Z}$. -/
theorem isTopologicalBasis_range_singleton_int :
    IsTopologicalBasis (Set.range fun n : ℤ ↦ ({n} : Set ℤ)) :=
  isTopologicalBasis_range_singleton_of_discreteTopology ℤ

/-- Positive witness on discrete $\mathbb{Z}$: the collection of singletons $\{\{n\} \mid n \in
\mathbb{Z}\}$ is a $\sigma$-locally finite collection in $\mathbb{Z}$. -/
theorem isSigmaLocallyFiniteCollection_range_singleton_int :
    IsSigmaLocallyFiniteCollection (Set.range fun n : ℤ ↦ ({n} : Set ℤ)) :=
  isSigmaLocallyFiniteCollection_range_singleton_of_discreteTopology ℤ

/-- Positive witness on discrete $\mathbb{Z}$: $\mathbb{Z}$ is metrizable, deduced via
Nagata–Smirnov sufficiency from its locally finite singleton basis. -/
theorem metrizableSpace_int : MetrizableSpace ℤ :=
  metrizableSpace_of_t3Space_isSigmaLocallyFiniteCollection_basis
    isTopologicalBasis_range_singleton_int isSigmaLocallyFiniteCollection_range_singleton_int

end Witnesses

end TopologicalSpace
