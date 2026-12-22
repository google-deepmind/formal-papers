module

public import PaperLib.Topology.Compactness.FeeblyCompact

/-!
# Corson $\Sigma$-Products, Countable Diagonal Extraction, and Product Feebly Compact Theorems

This module develops the topological theory of Corson $\Sigma$-products
(`TopologicalSpace.corsonSigmaProduct`), countable diagonal extraction, Engelking's countable
product theorem for sequentially compact spaces, the Dow--Porter--Stephenson--Woods product
theorems for sequentially feebly compact and feebly compact spaces, Gutik--Ravsky's sequential
feeble compactness theorem for $\Sigma$-products, and nontrivial witnesses separating countable
compactness and sequential feeble compactness from compactness.

## Main declarations

- `TopologicalSpace.corsonSigmaProduct`, `TopologicalSpace.corsonSigmaProduct_def`,
  `TopologicalSpace.mem_corsonSigmaProduct_iff`, `TopologicalSpace.self_mem_corsonSigmaProduct`,
  `TopologicalSpace.corsonSigmaProduct_eq_univ_of_countable`,
  `TopologicalSpace.mem_corsonSigmaProduct_of_finite_diff`,
  `TopologicalSpace.dense_corsonSigmaProduct`,
  `TopologicalSpace.dense_corsonSigmaProduct_inter_pi`,
  `TopologicalSpace.dense_preimage_corsonSigmaProduct_pi`,
  `TopologicalSpace.closure_pi_subset_corsonSigmaProduct`,
  `TopologicalSpace.closure_subset_corsonSigmaProduct_of_countable`,
  `TopologicalSpace.closure_singleton_corsonSigmaProduct`: definition, density, and closure API
  for Corson $\Sigma$-products.
- `countable_diagonal_extraction`, `seqCompactSpace_pi_countable`,
  `seqCompactSpace_corsonSigmaProduct`, `countablyCompactSpace_corsonSigmaProduct`,
  `omegaBoundedSpace_corsonSigmaProduct`: countable diagonalization and compactness properties
  of countable products and $\Sigma$-products.
- `sequentiallyFeeblyCompactSpace_pi_countable`,
  `sequentiallyFeeblyCompactSpace_corsonSigmaProduct`, `sequentiallyFeeblyCompactSpace_pi`,
  `feeblyCompactSpace_prod_of_sequentiallyFeeblyCompactSpace`,
  `feeblyCompactSpace_pi_of_subsingleton_not_sequentiallyFeeblyCompact`: product and
  $\Sigma$-product permanence theorems for sequential feeble compactness and feeble compactness.
- `nontrivial_corsonSigmaProduct`, `not_compactSpace_corsonSigmaProduct`, and concrete witnesses
  on `TopologicalSpace.corsonSigmaProduct (fun _ : ℝ ↦ (false : Bool))`.
-/

@[expose] public section

open Filter Function Set Topology

/-! ### Corson $\Sigma$-product definition, density, and closure API -/

namespace TopologicalSpace

section CorsonSigmaProduct

variable {ι : Type*} {X : ι → Type*}

/-- The Corson $\Sigma$-product based at `base : ∀ i, X i`: the set of all points in the product
$\prod_{i \in \iota} X_i$ differing from `base` on at most countably many coordinates. -/
def corsonSigmaProduct (base : ∀ i, X i) : Set (∀ i, X i) :=
  {x | {i | x i ≠ base i}.Countable}

/-- Definitional unfolding of `TopologicalSpace.corsonSigmaProduct`. -/
theorem corsonSigmaProduct_def (base : ∀ i, X i) :
    corsonSigmaProduct base = {x | {i | x i ≠ base i}.Countable} := rfl

/-- Membership characterization for `TopologicalSpace.corsonSigmaProduct`. -/
@[simp, grind =] theorem mem_corsonSigmaProduct_iff {base x : ∀ i, X i} :
    x ∈ corsonSigmaProduct base ↔ {i | x i ≠ base i}.Countable := Iff.rfl

/-- The basepoint belongs to its own Corson $\Sigma$-product. -/
theorem self_mem_corsonSigmaProduct (base : ∀ i, X i) : base ∈ corsonSigmaProduct base := by
  simp

/-- Over a countable index type, the Corson $\Sigma$-product equals the full product. -/
theorem corsonSigmaProduct_eq_univ_of_countable [Countable ι] (base : ∀ i, X i) :
    corsonSigmaProduct base = univ :=
  eq_univ_of_forall fun _ ↦ to_countable _

/-- Modifying a point of a Corson $\Sigma$-product at finitely many coordinates stays inside the
$\Sigma$-product. -/
theorem mem_corsonSigmaProduct_of_finite_diff {base x : ∀ i, X i}
    (hfin : {i | x i ≠ base i}.Finite) : x ∈ corsonSigmaProduct base :=
  hfin.countable

/-- For any family of dense subsets containing the coordinates of `base`, their product intersects
`corsonSigmaProduct base` in a dense subset of the ambient product space. -/
theorem dense_corsonSigmaProduct_inter_pi [∀ i, TopologicalSpace (X i)] (base : ∀ i, X i)
    {D : ∀ i, Set (X i)} (hD : ∀ i, Dense (D i)) (hbase : ∀ i, base i ∈ D i) :
    Dense (corsonSigmaProduct base ∩ univ.pi D) := by
  classical
  refine dense_iff_inter_open.mpr fun U hUo ⟨f, hfU⟩ ↦ ?_
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hUo f hfU
  have hex : ∀ i, i ∈ I → ∃ y : X i, y ∈ u i ∩ D i := fun i hi ↦
    (hD i).inter_open_nonempty (u i) (hu i hi).1 ⟨f i, (hu i hi).2⟩
  let z : ∀ i, X i := fun i ↦ if hi : i ∈ I then (hex i hi).choose else base i
  refine ⟨z, hIu fun i hi ↦ ?_, mem_corsonSigmaProduct_of_finite_diff <|
    I.finite_toSet.subset fun i hi ↦ by
      by_contra hnot; exact hi (dite_eq_right hnot),
    fun i _ ↦ ?_⟩
  · dsimp only [z]
    rw [dite_eq_left (Finset.mem_coe.mp hi)]
    exact (hex i (Finset.mem_coe.mp hi)).choose_spec.1
  · dsimp only [z]; split_ifs with hi
    · exact (hex i hi).choose_spec.2
    · exact hbase i

/-- Every Corson $\Sigma$-product is dense in the ambient product space. -/
theorem dense_corsonSigmaProduct [∀ i, TopologicalSpace (X i)] (base : ∀ i, X i) :
    Dense (corsonSigmaProduct base) := by
  simpa [pi_univ] using dense_corsonSigmaProduct_inter_pi base
    (D := fun _ ↦ univ) (fun _ ↦ dense_univ) (fun _ ↦ mem_univ _)

/-- For any family of dense subsets containing the coordinates of `base`, the preimage of their
product inside the subspace `corsonSigmaProduct base` is dense in `corsonSigmaProduct base`. -/
theorem dense_preimage_corsonSigmaProduct_pi [∀ i, TopologicalSpace (X i)] (base : ∀ i, X i)
    {D : ∀ i, Set (X i)} (hD : ∀ i, Dense (D i)) (hbase : ∀ i, base i ∈ D i) :
    Dense ((Subtype.val : corsonSigmaProduct base → ∀ i, X i) ⁻¹' univ.pi D) := by
  refine dense_iff_inter_open.mpr fun V hVo ⟨x, hxV⟩ ↦ ?_
  obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hVo
  obtain ⟨z, hzU, hzSigma, hzD⟩ :=
    (dense_corsonSigmaProduct_inter_pi base hD hbase).inter_open_nonempty U hUo ⟨x.val, hxV⟩
  exact ⟨⟨z, hzSigma⟩, hzU, hzD⟩

/-- In a product of $T_1$ spaces, the box product of coordinatewise closures of any countable subset
of a Corson $\Sigma$-product remains inside the $\Sigma$-product. -/
theorem closure_pi_subset_corsonSigmaProduct [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)]
    (base : ∀ i, X i) {C : Set (∀ i, X i)} (hC : C ⊆ corsonSigmaProduct base)
    (hC_cnt : C.Countable) :
    univ.pi (fun i ↦ closure (eval i '' C)) ⊆ corsonSigmaProduct base := by
  intro x hx
  let B : Set ι := ⋃ y ∈ C, {i : ι | y i ≠ base i}
  have hB : B.Countable := hC_cnt.biUnion fun y hy ↦ hC hy
  refine hB.mono fun i hi ↦ ?_
  by_contra hiB
  have himg : eval i '' C ⊆ ({base i} : Set (X i)) := by
    rintro _ ⟨y, hyC, rfl⟩
    by_contra hne
    exact hiB (mem_iUnion₂.mpr ⟨y, hyC, hne⟩)
  exact hi (closure_minimal himg isClosed_singleton (hx i (mem_univ i)))

/-- In a product of $T_1$ spaces, the closure in the ambient product of any countable subset of a
Corson $\Sigma$-product is contained in the $\Sigma$-product. -/
theorem closure_subset_corsonSigmaProduct_of_countable [∀ i, TopologicalSpace (X i)]
    [∀ i, T1Space (X i)] (base : ∀ i, X i) {C : Set (∀ i, X i)}
    (hC : C ⊆ corsonSigmaProduct base) (hC_cnt : C.Countable) :
    closure C ⊆ corsonSigmaProduct base := by
  have hsub : C ⊆ univ.pi (fun i ↦ eval i '' C) :=
    fun y hy i _ ↦ mem_image_of_mem (eval i) hy
  calc
    closure C ⊆ closure (univ.pi (fun i ↦ eval i '' C)) := closure_mono hsub
    _ = univ.pi (fun i ↦ closure (eval i '' C)) := closure_pi_set univ _
    _ ⊆ corsonSigmaProduct base := closure_pi_subset_corsonSigmaProduct base hC hC_cnt

/-- The closure of a singleton inside a Corson $\Sigma$-product is the restriction of the product
of coordinatewise singleton closures. -/
theorem closure_singleton_corsonSigmaProduct [∀ i, TopologicalSpace (X i)] (base : ∀ i, X i)
    (x : corsonSigmaProduct base) :
    closure ({x} : Set (corsonSigmaProduct base)) =
      Subtype.val ⁻¹' univ.pi (fun i ↦ closure ({x.val i} : Set (X i))) := by
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, image_singleton]
  have hsing : ({x.val} : Set (∀ i, X i)) = univ.pi (fun i ↦ ({x.val i} : Set (X i))) := by
    ext y
    simp [funext_iff]
  rw [hsing, closure_pi_set]

end CorsonSigmaProduct

end TopologicalSpace

/-! ### Private helpers for diagonal extraction and countable support extension -/

section PrivateHelpers

private lemma eventually_of_strictMono_mem_range {P : ℕ → Prop} {ψ φ : ℕ → ℕ}
    (hψ : StrictMono ψ) (hφ : StrictMono φ)
    (hmem : ∀ᶠ n in atTop, φ n ∈ range ψ) (hP : ∀ᶠ j in atTop, P (ψ j)) :
    ∀ᶠ n in atTop, P (φ n) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hmem
  obtain ⟨K, hK⟩ := eventually_atTop.mp hP
  refine eventually_atTop.mpr ⟨max N₁ (ψ K), fun n hn ↦ ?_⟩
  obtain ⟨j, hj⟩ := hN₁ n ((le_max_left _ _).trans hn)
  have hKj : K ≤ j :=
    hψ.le_iff_le.mp (hj.symm ▸ ((le_max_right _ _).trans hn).trans (hφ.id_le n))
  exact hj ▸ hK j hKj

private lemma exists_finset_open_box_subset {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {U : Set (∀ i, X i)} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ (I : Finset ι) (W : ∀ i, Set (X i)),
      (∀ i, IsOpen (W i)) ∧ (∀ i, (W i).Nonempty) ∧
      (∀ i, i ∉ I → W i = univ) ∧ univ.pi W ⊆ U := by
  classical
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hUo x hxU
  refine ⟨I, fun i ↦ if i ∈ I then u i else univ,
    fun i ↦ by dsimp only; split_ifs with hi; exacts [(hu i hi).1, isOpen_univ],
    fun i ↦ by dsimp only; split_ifs with hi; exacts [⟨x i, (hu i hi).2⟩, ⟨x i, mem_univ _⟩],
    fun i hi ↦ ite_eq_right hi,
    fun y hy ↦ hIu fun i hi ↦ ?_⟩
  have hyi := hy i (mem_univ i)
  dsimp only at hyi
  rwa [ite_eq_left (Finset.mem_coe.mp hi)] at hyi

private def corsonExtend {ι : Type*} {X : ι → Type*} (base : ∀ i, X i) {B : Set ι}
    (hB : B.Countable) [DecidablePred (· ∈ B)] (c : ∀ i : B, X i.val) :
    TopologicalSpace.corsonSigmaProduct base :=
  ⟨fun i ↦ if hi : i ∈ B then c ⟨i, hi⟩ else base i,
    hB.mono fun i hi ↦ by
      by_contra hnot
      exact hi (dite_eq_right hnot)⟩

private lemma continuous_corsonExtend {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (base : ∀ i, X i) {B : Set ι}
    (hB : B.Countable) [DecidablePred (· ∈ B)] :
    Continuous (corsonExtend base hB) :=
  Continuous.subtype_mk (continuous_pi fun i ↦ by
    by_cases hi : i ∈ B
    · simpa [corsonExtend, hi] using continuous_apply (⟨i, hi⟩ : B)
    · simpa [corsonExtend, hi] using continuous_const) _

end PrivateHelpers

/-! ### Countable diagonal extraction and Engelking's countable product theorem -/

section CountableDiagonalAndSeqCompact

/-- Every antitone sequence of infinite subsets of $\mathbb{N}$ admits a strictly increasing
diagonal sequence eventually entering each term of the family. -/
theorem countable_diagonal_extraction {S : ℕ → Set ℕ} (hanti : Antitone S)
    (hinf : ∀ m, (S m).Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∀ᶠ k in atTop, φ k ∈ S m := by
  classical
  have hstep : ∀ k n : ℕ, ∃ n' : ℕ, n < n' ∧ n' ∈ S k := fun k n ↦ by
    obtain ⟨n', hn'S, hn'le⟩ := ((hinf k).sdiff (finite_le_nat n)).nonempty
    exact ⟨n', Nat.lt_of_not_ge hn'le, hn'S⟩
  let φ : ℕ → ℕ := Nat.rec (hinf 0).nonempty.some fun k prev ↦ (hstep (k + 1) prev).choose
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep (k + 1) (φ k)).choose_spec.1
  have hφ_mem : ∀ k, φ k ∈ S k := fun k ↦ by
    cases k with
    | zero => exact (hinf 0).nonempty.some_mem
    | succ k => exact (hstep (k + 1) (φ k)).choose_spec.2
  exact ⟨φ, hφ_mono, fun m ↦ eventually_atTop.mpr ⟨m, fun k hk ↦ hanti hk (hφ_mem k)⟩⟩

private lemma exists_diagonal_subseq_of_countable {ι : Type*} [Countable ι]
    {P : ι → (ℕ → ℕ) → Prop}
    (hstep : ∀ i (ψ : ℕ → ℕ), StrictMono ψ → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ψ ∘ ρ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : ι, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i ψ ∧ ∀ᶠ n in atTop, φ n ∈ range ψ := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  let step : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ} := fun m p ↦
    if h : ∃ i : ι, f i = m then
      let hex := hstep h.choose p.val p.property
      ⟨p.val ∘ hex.choose, p.property.comp hex.choose_spec.1⟩
    else p
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := Nat.rec ⟨id, strictMono_id⟩ step
  have hsub : ∀ m, range (seq (m + 1)).val ⊆ range (seq m).val := fun m ↦ by
    dsimp only [seq, step]
    split_ifs with h
    · dsimp only
      exact range_comp_subset_range _ _
    · exact Subset.rfl
  obtain ⟨φ, hφ_mono, hφ_ev⟩ := countable_diagonal_extraction
    (antitone_nat_of_succ_le hsub) (fun m ↦ infinite_range_of_injective (seq m).property.injective)
  refine ⟨φ, hφ_mono, fun i ↦ ⟨(seq (f i + 1)).val, (seq (f i + 1)).property, ?_, hφ_ev (f i + 1)⟩⟩
  have hex : ∃ j : ι, f j = f i := ⟨i, rfl⟩
  have hch : hex.choose = i := hf hex.choose_spec
  have hstep_eq : (seq (f i + 1)).val =
      (seq (f i)).val ∘ (hstep hex.choose (seq (f i)).val (seq (f i)).property).choose := by
    change (step (f i) (seq (f i))).val = _
    simp [step, hex]
  have hP : P hex.choose (seq (f i + 1)).val := by
    rw [hstep_eq]
    exact (hstep hex.choose (seq (f i)).val (seq (f i)).property).choose_spec.2
  rwa [hch] at hP

/-- Every countable product of sequentially compact topological spaces is sequentially compact. -/
theorem seqCompactSpace_pi_countable {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, SeqCompactSpace (X i)] :
    SeqCompactSpace (∀ i, X i) := by
  refine ⟨fun u _ ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hcoord⟩ := exists_diagonal_subseq_of_countable
    (P := fun i ψ ↦ ∃ y : X i, Tendsto (fun k ↦ u (ψ k) i) atTop (𝓝 y))
    fun i ψ _ ↦ by
      obtain ⟨y, ρ, hρ, hlim⟩ := SeqCompactSpace.tendsto_subseq (fun k ↦ u (ψ k) i)
      exact ⟨ρ, hρ, y, hlim⟩
  have hlim_i : ∀ i : ι, ∃ y : X i, Tendsto (fun k ↦ u (φ k) i) atTop (𝓝 y) := fun i ↦ by
    obtain ⟨ψ, hψ_mono, ⟨y, hy⟩, hmem⟩ := hcoord i
    exact ⟨y, tendsto_nhds.mpr fun W hWo hyW ↦
      eventually_of_strictMono_mem_range (P := fun n ↦ u n i ∈ W)
        hψ_mono hφ_mono hmem (hy.eventually (hWo.mem_nhds hyW))⟩
  choose y hy using hlim_i
  exact ⟨y, mem_univ y, φ, hφ_mono, tendsto_pi_nhds.mpr hy⟩

/-- Every Corson $\Sigma$-product of sequentially compact spaces is sequentially compact. -/
theorem seqCompactSpace_corsonSigmaProduct {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, SeqCompactSpace (X i)] (base : ∀ i, X i) :
    SeqCompactSpace (TopologicalSpace.corsonSigmaProduct base) := by
  classical
  refine ⟨fun u _ ↦ ?_⟩
  let B : Set ι := ⋃ n : ℕ, {i : ι | (u n).val i ≠ base i}
  have hB : B.Countable := countable_iUnion fun n ↦ (u n).property
  have : Countable B := hB.to_subtype
  have : SeqCompactSpace (∀ i : B, X i.val) := seqCompactSpace_pi_countable
  let v : ℕ → ∀ i : B, X i.val := fun n i ↦ (u n).val i.val
  obtain ⟨b, -, φ, hφ_mono, hlim⟩ := isSeqCompact_univ (fun n ↦ mem_univ (v n))
  have hcomp : corsonExtend base hB ∘ v = u := funext fun n ↦ Subtype.ext <| funext fun i ↦ by
    dsimp only [comp_apply, corsonExtend, v]
    split_ifs with hi
    · rfl
    · by_contra hne
      exact hi (mem_iUnion.mpr ⟨n, Ne.symm hne⟩)
  refine ⟨corsonExtend base hB b, mem_univ _, φ, hφ_mono, ?_⟩
  have hlim' := ((continuous_corsonExtend base hB).tendsto b).comp hlim
  rwa [← Function.comp_assoc, hcomp] at hlim'

/-- Every Corson $\Sigma$-product of compact spaces is countably compact. -/
theorem countablyCompactSpace_corsonSigmaProduct {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] (base : ∀ i, X i) :
    CountablyCompactSpace (TopologicalSpace.corsonSigmaProduct base) := by
  classical
  refine ⟨IsCountablyCompact.of_seq_clusterPt fun u _ ↦ ?_⟩
  let B : Set ι := ⋃ n : ℕ, {i : ι | (u n).val i ≠ base i}
  have hB : B.Countable := countable_iUnion fun n ↦ (u n).property
  let v : ℕ → ∀ i : B, X i.val := fun n i ↦ (u n).val i.val
  obtain ⟨b, -, hb⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt v
      (Eventually.of_forall fun _ ↦ mem_univ _)
  have hcomp : corsonExtend base hB ∘ v = u := funext fun n ↦ Subtype.ext <| funext fun i ↦ by
    dsimp only [comp_apply, corsonExtend, v]
    split_ifs with hi
    · rfl
    · by_contra hne
      exact hi (mem_iUnion.mpr ⟨n, Ne.symm hne⟩)
  refine ⟨corsonExtend base hB b, mem_univ _, mapClusterPt_iff_frequently.mpr fun s hs ↦ ?_⟩
  have hfreq := mapClusterPt_iff_frequently.mp hb (corsonExtend base hB ⁻¹' s)
    ((continuous_corsonExtend base hB).continuousAt.preimage_mem_nhds hs)
  exact hfreq.mono fun n hn ↦ by simpa [← congrFun hcomp n] using hn

/-- Every Corson $\Sigma$-product of $T_1$ $\omega$-bounded spaces is $\omega$-bounded. -/
theorem omegaBoundedSpace_corsonSigmaProduct {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)] [∀ i, OmegaBoundedSpace (X i)]
    (base : ∀ i, X i) : OmegaBoundedSpace (TopologicalSpace.corsonSigmaProduct base) :=
  ⟨fun A hA ↦ by
    let C : Set (∀ i, X i) := Subtype.val '' A
    have hC_sub : C ⊆ TopologicalSpace.corsonSigmaProduct base := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
    have hC_cnt : C.Countable := hA.image _
    let K : Set (∀ i, X i) := univ.pi fun i ↦ closure (eval i '' C)
    have hK_cpt : IsCompact K := isCompact_univ_pi fun i ↦
      OmegaBoundedSpace.isCompact_closure_of_countable _ (hC_cnt.image _)
    have hK_closed : IsClosed K := isClosed_set_pi fun _ _ ↦ isClosed_closure
    have hcl_le : closure C ⊆ K :=
      closure_minimal (fun x hx i _ ↦ subset_closure (mem_image_of_mem (eval i) hx)) hK_closed
    have hcl_sub : closure C ⊆ TopologicalSpace.corsonSigmaProduct base :=
      hcl_le.trans (TopologicalSpace.closure_pi_subset_corsonSigmaProduct base hC_sub hC_cnt)
    have himg : Subtype.val '' closure A = closure C := by
      rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, image_preimage_eq_inter_range,
        Subtype.range_coe, inter_eq_left.mpr hcl_sub]
    exact IsEmbedding.subtypeVal.isCompact_iff.mpr
      (himg ▸ hK_cpt.of_isClosed_subset isClosed_closure hcl_le)⟩

end CountableDiagonalAndSeqCompact

/-! ### Product and $\Sigma$-product theorems for feebly compact spaces -/

section ProductFeeblyCompact

/-- Every countable product of sequentially feebly compact spaces is sequentially feebly
compact. -/
theorem sequentiallyFeeblyCompactSpace_pi_countable {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, SequentiallyFeeblyCompactSpace (X i)] :
    SequentiallyFeeblyCompactSpace (∀ i, X i) := by
  classical
  refine ⟨fun U hUo hUne ↦ ?_⟩
  choose I W hWo hWne _ hWsub using fun n ↦ exists_finset_open_box_subset (hUo n) (hUne n)
  obtain ⟨φ, hφ_mono, hcoord⟩ := exists_diagonal_subseq_of_countable
    (P := fun i ψ ↦ ∃ y : X i, ∀ O : Set (X i), IsOpen O → y ∈ O →
      ∀ᶠ k in atTop, (O ∩ W (ψ k) i).Nonempty)
    fun i ψ _ ↦ by
      obtain ⟨y, ρ, hρ, hy⟩ := SequentiallyFeeblyCompactSpace.exists_tendsto_of_open_nonempty
        (fun k ↦ W (ψ k) i) (fun k ↦ hWo (ψ k) i) (fun k ↦ hWne (ψ k) i)
      exact ⟨ρ, hρ, y, hy⟩
  have hlim_i : ∀ i : ι, ∃ y : X i, ∀ O : Set (X i), IsOpen O → y ∈ O →
      ∀ᶠ n in atTop, (O ∩ W (φ n) i).Nonempty := fun i ↦ by
    obtain ⟨ψ, hψ_mono, ⟨y, hy⟩, hmem⟩ := hcoord i
    exact ⟨y, fun O hOo hyO ↦
      eventually_of_strictMono_mem_range (P := fun n ↦ (O ∩ W n i).Nonempty)
        hψ_mono hφ_mono hmem (hy O hOo hyO)⟩
  choose y hy using hlim_i
  refine ⟨y, φ, hφ_mono, fun G hGo hyG ↦ ?_⟩
  obtain ⟨J, O, hO, hJG⟩ := isOpen_pi_iff.mp hGo y hyG
  have hev : ∀ i ∈ J, ∀ᶠ n in atTop, (O i ∩ W (φ n) i).Nonempty := fun i hi ↦
    hy i (O i) (hO i hi).1 (hO i hi).2
  refine (J.eventually_all.mpr hev).mono fun n hn ↦ ?_
  let z : ∀ i, X i := fun i ↦
    if hi : i ∈ J then (hn i hi).some else (hWne (φ n) i).some
  refine ⟨z, hJG fun i hi ↦ ?_, hWsub (φ n) fun i _ ↦ ?_⟩
  · dsimp only [z]
    rw [dite_eq_left (Finset.mem_coe.mp hi)]
    exact (hn i (Finset.mem_coe.mp hi)).some_mem.1
  · dsimp only [z]; split_ifs with hi
    · exact (hn i hi).some_mem.2
    · exact (hWne (φ n) i).some_mem

/-- Every Corson $\Sigma$-product of sequentially feebly compact spaces is sequentially feebly
compact. -/
theorem sequentiallyFeeblyCompactSpace_corsonSigmaProduct {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, SequentiallyFeeblyCompactSpace (X i)] (base : ∀ i, X i) :
    SequentiallyFeeblyCompactSpace (TopologicalSpace.corsonSigmaProduct base) := by
  classical
  refine ⟨fun U hUo hUne ↦ ?_⟩
  have hopen_ext : ∀ n, ∃ U' : Set (∀ i, X i), IsOpen U' ∧ Subtype.val ⁻¹' U' = U n :=
    fun n ↦ isOpen_induced_iff.mp (hUo n)
  choose U' hU'o hU'eq using hopen_ext
  have hU'ne : ∀ n, (U' n).Nonempty := fun n ↦ by
    obtain ⟨x, hx⟩ := hUne n
    rw [← hU'eq n] at hx
    exact ⟨x.val, hx⟩
  choose I W hWo hWne hWuniv hWsub using fun n ↦ exists_finset_open_box_subset (hU'o n) (hU'ne n)
  let B : Set ι := ⋃ n : ℕ, (I n : Set ι)
  have hB : B.Countable := countable_iUnion fun n ↦ (I n).countable_toSet
  have : Countable B := hB.to_subtype
  have : SequentiallyFeeblyCompactSpace (∀ i : B, X i.val) :=
    sequentiallyFeeblyCompactSpace_pi_countable
  let WB : ℕ → Set (∀ i : B, X i.val) := fun n ↦ univ.pi (fun i : B ↦ W n i.val)
  have hWBo : ∀ n, IsOpen (WB n) := fun n ↦ by
    have hfin : (Subtype.val ⁻¹' (I n : Set ι) : Set B).Finite :=
      (I n).finite_toSet.preimage Subtype.val_injective.injOn
    have heq : WB n = (Subtype.val ⁻¹' (I n : Set ι) : Set B).pi (fun i : B ↦ W n i.val) := by
      ext c
      refine ⟨fun hc i _ ↦ hc i (mem_univ i), fun hc i _ ↦ ?_⟩
      by_cases hi : i.val ∈ I n
      · exact hc i hi
      · dsimp only
        rw [hWuniv n i.val hi]
        exact mem_univ _
    rw [heq]
    exact isOpen_set_pi hfin fun i _ ↦ hWo n i.val
  have hWBne : ∀ n, (WB n).Nonempty := fun n ↦
    ⟨fun i : B ↦ (hWne n i.val).some, fun i _ ↦ (hWne n i.val).some_mem⟩
  obtain ⟨b, φ, hφ_mono, hb⟩ :=
    SequentiallyFeeblyCompactSpace.exists_tendsto_of_open_nonempty WB hWBo hWBne
  have hext_mem : ∀ n (c : ∀ i : B, X i.val), c ∈ WB n → corsonExtend base hB c ∈ U n := by
    intro n c hc
    rw [← hU'eq n]
    refine hWsub n fun i _ ↦ ?_
    dsimp only [corsonExtend]
    split_ifs with hi
    · exact hc ⟨i, hi⟩ (mem_univ _)
    · rw [hWuniv n i fun hiIn ↦ hi (mem_iUnion.mpr ⟨n, hiIn⟩)]
      exact mem_univ _
  refine ⟨corsonExtend base hB b, φ, hφ_mono, fun G hGo hGb ↦ ?_⟩
  refine (hb (corsonExtend base hB ⁻¹' G) (hGo.preimage (continuous_corsonExtend base hB)) hGb).mono
    fun k ⟨c, hcG, hcWB⟩ ↦ ⟨corsonExtend base hB c, hcG, hext_mem (φ k) c hcWB⟩

/-- Every arbitrary product of sequentially feebly compact spaces is sequentially feebly
compact. -/
theorem sequentiallyFeeblyCompactSpace_pi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, SequentiallyFeeblyCompactSpace (X i)] :
    SequentiallyFeeblyCompactSpace (∀ i, X i) := by
  by_cases hne : Nonempty (∀ i, X i)
  · let base : ∀ i, X i := hne.some
    have : SequentiallyFeeblyCompactSpace (TopologicalSpace.corsonSigmaProduct base) :=
      sequentiallyFeeblyCompactSpace_corsonSigmaProduct base
    have hdense :
        DenseRange (Subtype.val : TopologicalSpace.corsonSigmaProduct base → ∀ i, X i) := by
      change Dense (range (Subtype.val : TopologicalSpace.corsonSigmaProduct base → ∀ i, X i))
      rw [Subtype.range_coe]
      exact TopologicalSpace.dense_corsonSigmaProduct base
    exact SequentiallyFeeblyCompactSpace.of_denseRange continuous_subtypeVal hdense
  · exact ⟨fun _ _ hUne ↦ (hne ⟨(hUne 0).some⟩).elim⟩

/-- The binary product of a feebly compact space and a sequentially feebly compact space is feebly
compact. -/
theorem feeblyCompactSpace_prod_of_sequentiallyFeeblyCompactSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [FeeblyCompactSpace X]
    [SequentiallyFeeblyCompactSpace Y] : FeeblyCompactSpace (X × Y) := by
  classical
  refine feeblyCompactSpace_iff_exists_clusterPt_open.mpr fun W hWo hWne ↦ ?_
  have hrect : ∀ n, ∃ U : Set X, ∃ V : Set Y,
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ U ×ˢ V ⊆ W n := fun n ↦ by
    obtain ⟨⟨x₀, y₀⟩, hxy⟩ := hWne n
    obtain ⟨U, V, hUo, hVo, hx₀, hy₀, hUV⟩ := isOpen_prod_iff.mp (hWo n) x₀ y₀ hxy
    exact ⟨U, V, hUo, hVo, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hUV⟩
  choose U V hUo hVo hUne hVne hUV using hrect
  obtain ⟨y, φ, hφ_mono, hy⟩ :=
    SequentiallyFeeblyCompactSpace.exists_tendsto_of_open_nonempty V hVo hVne
  obtain ⟨x, hx⟩ := feeblyCompactSpace_iff_exists_clusterPt_open.mp inferInstance
    (U ∘ φ) (fun k ↦ hUo (φ k)) (fun k ↦ hUne (φ k))
  refine ⟨(x, y), fun Q hQo hxyQ ↦ ?_⟩
  obtain ⟨G, O, hGo, hOo, hxG, hyO, hGO⟩ := isOpen_prod_iff.mp hQo x y hxyQ
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hy O hOo hyO)
  have hS_inf : ({k : ℕ | (G ∩ U (φ k)).Nonempty} \ {k : ℕ | k < K}).Infinite :=
    (hx G hGo hxG).sdiff (finite_lt_nat K)
  refine (hS_inf.image hφ_mono.injective.injOn).mono ?_
  rintro _ ⟨k, ⟨⟨a, haG, haU⟩, hkK⟩, rfl⟩
  obtain ⟨b, hbO, hbV⟩ := hK k (Nat.le_of_not_lt hkK)
  exact ⟨(a, b), hGO ⟨haG, hbO⟩, hUV (φ k) ⟨haU, hbV⟩⟩

/-- Every product of feebly compact spaces in which at most one factor fails to be sequentially
feebly compact is feebly compact. -/
theorem feeblyCompactSpace_pi_of_subsingleton_not_sequentiallyFeeblyCompact {ι : Type*}
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, FeeblyCompactSpace (X i)]
    (hsub : {i : ι | ¬ SequentiallyFeeblyCompactSpace (X i)}.Subsingleton) :
    FeeblyCompactSpace (∀ i, X i) := by
  classical
  by_cases hall : ∀ i, SequentiallyFeeblyCompactSpace (X i)
  · have : SequentiallyFeeblyCompactSpace (∀ i, X i) := sequentiallyFeeblyCompactSpace_pi
    exact SequentiallyFeeblyCompactSpace.toFeeblyCompactSpace
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hrest : ∀ j : {j : ι // j ≠ i₀}, SequentiallyFeeblyCompactSpace (X j.val) := fun j ↦ by
      by_contra hnot
      exact j.property (hsub hnot hi₀)
    have : SequentiallyFeeblyCompactSpace (∀ j : {j : ι // j ≠ i₀}, X j.val) :=
      sequentiallyFeeblyCompactSpace_pi
    have : FeeblyCompactSpace (X i₀ × ∀ j : {j : ι // j ≠ i₀}, X j.val) :=
      feeblyCompactSpace_prod_of_sequentiallyFeeblyCompactSpace
    exact (Homeomorph.feeblyCompactSpace_iff (Homeomorph.piSplitAt i₀ X)).mpr inferInstance

end ProductFeeblyCompact

/-! ### Nontriviality, non-compactness, and concrete witnesses -/

section Witnesses

/-- A Corson $\Sigma$-product with at least one nontrivial factor is nontrivial. -/
theorem nontrivial_corsonSigmaProduct {ι : Type*} {X : ι → Type*}
    (base : ∀ i, X i) (hnt : ∃ i : ι, Nontrivial (X i)) :
    Nontrivial (TopologicalSpace.corsonSigmaProduct base) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hnt
  obtain ⟨y, hy⟩ := exists_ne (base i₀)
  let x : ∀ i, X i := Function.update base i₀ y
  have hx_mem : x ∈ TopologicalSpace.corsonSigmaProduct base :=
    TopologicalSpace.mem_corsonSigmaProduct_of_finite_diff <|
      (finite_singleton i₀).subset fun i hi ↦ by
        by_contra hne
        exact hi (Function.update_of_ne (fun h ↦ hne (mem_singleton_iff.mpr h)) y base)
  refine ⟨⟨⟨base, TopologicalSpace.self_mem_corsonSigmaProduct base⟩, ⟨x, hx_mem⟩, fun heq ↦ ?_⟩⟩
  have hval := congrFun (congrArg Subtype.val heq) i₀
  exact hy (by simpa [x] using hval.symm)

/-- A Corson $\Sigma$-product of nontrivial Hausdorff spaces over an uncountable index type is not
compact, because it is a proper dense subspace of the ambient Hausdorff product. -/
theorem not_compactSpace_corsonSigmaProduct {ι : Type*} [Uncountable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, Nontrivial (X i)] (base : ∀ i, X i) :
    ¬ CompactSpace (TopologicalSpace.corsonSigmaProduct base) := by
  intro hcpt
  have hcomp : IsCompact (TopologicalSpace.corsonSigmaProduct base) :=
    isCompact_iff_compactSpace.mpr hcpt
  have hEq : TopologicalSpace.corsonSigmaProduct base = univ :=
    hcomp.isClosed.closure_eq.symm.trans (TopologicalSpace.dense_corsonSigmaProduct base).closure_eq
  choose y hy using fun i : ι ↦ exists_ne (base i)
  have hy_cnt : {i : ι | y i ≠ base i}.Countable :=
    TopologicalSpace.mem_corsonSigmaProduct_iff.mp (hEq ▸ mem_univ y)
  have huniv : ({i : ι | y i ≠ base i} : Set ι) = univ := eq_univ_of_forall hy
  exact not_countable_iff.mpr inferInstance (countable_univ_iff.mp (huniv ▸ hy_cnt))

/-- The Corson $\Sigma$-product of $\mathbb{R}$-many copies of `Bool` based at `false` is
nontrivial. -/
theorem nontrivial_corsonSigmaProduct_real_bool :
    Nontrivial (TopologicalSpace.corsonSigmaProduct (fun _ : ℝ ↦ (false : Bool))) :=
  nontrivial_corsonSigmaProduct _ ⟨0, inferInstance⟩

/-- The Corson $\Sigma$-product of $\mathbb{R}$-many copies of `Bool` based at `false` is
countably compact. -/
theorem countablyCompactSpace_corsonSigmaProduct_real_bool :
    CountablyCompactSpace (TopologicalSpace.corsonSigmaProduct (fun _ : ℝ ↦ (false : Bool))) :=
  countablyCompactSpace_corsonSigmaProduct _

/-- The Corson $\Sigma$-product of $\mathbb{R}$-many copies of `Bool` based at `false` is
sequentially compact. -/
theorem seqCompactSpace_corsonSigmaProduct_real_bool :
    SeqCompactSpace (TopologicalSpace.corsonSigmaProduct (fun _ : ℝ ↦ (false : Bool))) :=
  seqCompactSpace_corsonSigmaProduct _

/-- The Corson $\Sigma$-product of $\mathbb{R}$-many copies of `Bool` based at `false` is
$\omega$-bounded. -/
theorem omegaBoundedSpace_corsonSigmaProduct_real_bool :
    OmegaBoundedSpace (TopologicalSpace.corsonSigmaProduct (fun _ : ℝ ↦ (false : Bool))) :=
  have : OmegaBoundedSpace Bool := CompactSpace.toOmegaBoundedSpace
  omegaBoundedSpace_corsonSigmaProduct _

/-- The Corson $\Sigma$-product of $\mathbb{R}$-many copies of `Bool` based at `false` is
sequentially feebly compact. -/
theorem sequentiallyFeeblyCompactSpace_corsonSigmaProduct_real_bool :
    SequentiallyFeeblyCompactSpace
      (TopologicalSpace.corsonSigmaProduct (fun _ : ℝ ↦ (false : Bool))) := by
  have : SelectivelySequentiallyFeeblyCompactSpace Bool :=
    SeqCompactSpace.toSelectivelySequentiallyFeeblyCompactSpace
  have : SequentiallyFeeblyCompactSpace Bool :=
    SelectivelySequentiallyFeeblyCompactSpace.toSequentiallyFeeblyCompactSpace
  exact sequentiallyFeeblyCompactSpace_corsonSigmaProduct _

/-- The Corson $\Sigma$-product of $\mathbb{R}$-many copies of `Bool` based at `false` is not
compact. -/
theorem not_compactSpace_corsonSigmaProduct_real_bool :
    ¬ CompactSpace (TopologicalSpace.corsonSigmaProduct (fun _ : ℝ ↦ (false : Bool))) :=
  not_compactSpace_corsonSigmaProduct _

end Witnesses
