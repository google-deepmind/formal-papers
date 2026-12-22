module

public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Tuplewise Independence and Bernstein–Rademacher Parity Separations

Between pairwise independence and full mutual independence of an indexed family of random variables
lies the infinite hierarchy of $K$-tuplewise independence ($K \in \mathbb{N}$), requiring every
finite subfamily of cardinality $K$ to be mutually independent.

This module develops the general calculus of $K$-tuplewise independence on arbitrary measure and
probability spaces—characterizations of mutual independence across all orders and on finite index
types, invariance under injective reindexing, coordinatewise measurable and almost-everywhere
measurable postcomposition, and almost-everywhere congruence, downward monotonicity in $K$, and
equivalence with pairwise independence at $K = 2$—and proves that the hierarchy is strict at every
order $K \ge 1$ via Bernstein's two-coin exclusive-or triple and the $(K + 1)$-variable Rademacher
parity family built on `TauCeti.Probability.rademacherMeasure`.

## Main declarations

- `ProbabilityTheory.IsTuplewiseIndepFun`, `ProbabilityTheory.isTuplewiseIndepFun_iff`:
  $K$-tuplewise independence of an indexed family of maps under a measure.
- `ProbabilityTheory.iIndepFun_iff_forall_isTuplewiseIndepFun`,
  `ProbabilityTheory.isTuplewiseIndepFun_card_iff_iIndepFun`,
  `ProbabilityTheory.isTuplewiseIndepFun_zero`, `ProbabilityTheory.isTuplewiseIndepFun_one`:
  equivalences with mutual independence and automatic low-order tuplewise independence.
- `ProbabilityTheory.IsTuplewiseIndepFun.precomp`,
  `ProbabilityTheory.isTuplewiseIndepFun_precomp_equiv`,
  `ProbabilityTheory.IsTuplewiseIndepFun.comp`,
  `ProbabilityTheory.isTuplewiseIndepFun_comp_measurableEquiv`,
  `ProbabilityTheory.isTuplewiseIndepFun_congr`: functoriality and almost-everywhere congruence.
- `ProbabilityTheory.IsTuplewiseIndepFun.iIndepFun_of_subset`,
  `ProbabilityTheory.IsTuplewiseIndepFun.mono_of_forall_exists_superset`,
  `ProbabilityTheory.IsTuplewiseIndepFun.mono_of_le_card`,
  `ProbabilityTheory.IsTuplewiseIndepFun.mono_of_infinite`,
  `ProbabilityTheory.isTuplewiseIndepFun_two_iff`: downward monotonicity and pairwise equivalence.
- `ProbabilityTheory.indepFun_bool_of_singleton`, `ProbabilityTheory.bernsteinTwoCoinMeasure`,
  `ProbabilityTheory.xorTriple`, `ProbabilityTheory.exists_isTuplewiseIndepFun_two_not_three`:
  Boolean singleton criterion and Bernstein's exclusive-or separation ($K = 2$ vs $K = 3$).
- `ProbabilityTheory.rademacherTupleMeasure`, `ProbabilityTheory.rademacherParityFamily`,
  `ProbabilityTheory.map_rademacherParityFamily`,
  `ProbabilityTheory.isTuplewiseIndepFun_rademacherParityFamily`,
  `ProbabilityTheory.rademacherParityFamily_separation`,
  `ProbabilityTheory.exists_isTuplewiseIndepFun_not_succ`: $(K + 1)$-variable Rademacher parity
  separation of $K$-tuplewise from $(K + 1)$-tuplewise and mutual independence for all $K \ge 1$.

## References

* Giuseppe Cocco, Albert Guillén i Fàbregas, Josep Font-Segura, *A Refinement of Expurgation*,
  arXiv:2307.12162 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Definition, mutual-independence bridges, and closure of $K$-tuplewise independence -/

section HierarchyAndClosure

/-- A family of maps `X : ∀ i : ι, Ω → β i` into measurable spaces is **$K$-tuplewise independent**
under a measure `μ` if for every finite subset `s : Finset ι` of cardinality `s.card = K`, the
restricted subfamily `fun i : s ↦ X i` is mutually independent (`ProbabilityTheory.iIndepFun`)
under `μ`. -/
def IsTuplewiseIndepFun (K : ℕ) {Ω ι : Type*} [MeasurableSpace Ω] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (X : ∀ i, Ω → β i) (μ : Measure Ω := by volume_tac) : Prop :=
  ∀ s : Finset ι, s.card = K → iIndepFun (fun i : s ↦ X i) μ

variable {Ω ι : Type*} [MeasurableSpace Ω] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]

/-- Definitional expansion of `ProbabilityTheory.IsTuplewiseIndepFun`. -/
lemma isTuplewiseIndepFun_def (K : ℕ) (X : ∀ i, Ω → β i) (μ : Measure Ω) :
    IsTuplewiseIndepFun K X μ =
      (∀ s : Finset ι, s.card = K → iIndepFun (fun i : s ↦ X i) μ) := by rfl

/-- Characterization of `ProbabilityTheory.IsTuplewiseIndepFun` via `K`-element index subsets. -/
@[simp, grind =]
lemma isTuplewiseIndepFun_iff {K : ℕ} {X : ∀ i, Ω → β i} {μ : Measure Ω} :
    IsTuplewiseIndepFun K X μ ↔
      ∀ s : Finset ι, s.card = K → iIndepFun (fun i : s ↦ X i) μ := by rfl

/-- Elimination of `ProbabilityTheory.IsTuplewiseIndepFun` on a `K`-element `Finset ι`. -/
lemma IsTuplewiseIndepFun.iIndepFun_finset {K : ℕ} {X : ∀ i, Ω → β i} {μ : Measure Ω}
    (h : IsTuplewiseIndepFun K X μ) {s : Finset ι} (hs : s.card = K) :
    iIndepFun (fun i : s ↦ X i) μ := by exact h s hs

/-- Mutual independence (`ProbabilityTheory.iIndepFun`) implies $K$-tuplewise independence
(`ProbabilityTheory.IsTuplewiseIndepFun`) at every order $K \in \mathbb{N}$. -/
theorem iIndepFun.isTuplewiseIndepFun {X : ∀ i, Ω → β i} {μ : Measure Ω}
    (h : iIndepFun X μ) (K : ℕ) : IsTuplewiseIndepFun K X μ :=
  fun _ _ ↦ h.precomp Subtype.val_injective

/-- If `X` is $K$-tuplewise independent under `μ` for every $K \in \mathbb{N}$, then `X` is
mutually independent under `μ`. -/
theorem iIndepFun_of_forall_isTuplewiseIndepFun {X : ∀ i, Ω → β i} {μ : Measure Ω}
    (h : ∀ K : ℕ, IsTuplewiseIndepFun K X μ) : iIndepFun X μ :=
  iIndepFun_iff_finset.mpr fun s ↦ (h s.card).iIndepFun_finset rfl

/-- Mutual independence of an indexed family `X` is equivalent to $K$-tuplewise independence at
every finite order $K \in \mathbb{N}$. -/
theorem iIndepFun_iff_forall_isTuplewiseIndepFun {X : ∀ i, Ω → β i} {μ : Measure Ω} :
    iIndepFun X μ ↔ ∀ K : ℕ, IsTuplewiseIndepFun K X μ :=
  ⟨iIndepFun.isTuplewiseIndepFun, iIndepFun_of_forall_isTuplewiseIndepFun⟩

/-- On a finite index type `ι`, $|\iota|$-tuplewise independence implies mutual independence. -/
theorem IsTuplewiseIndepFun.iIndepFun_of_card [Fintype ι] {X : ∀ i, Ω → β i} {μ : Measure Ω}
    (h : IsTuplewiseIndepFun (Fintype.card ι) X μ) : iIndepFun X μ :=
  (h.iIndepFun_finset (s := Finset.univ) Finset.card_univ).precomp
    (g := fun i : ι ↦ (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset ι)))
    (fun _ _ hab ↦ congrArg Subtype.val hab)

/-- On a finite index type `ι`, $|\iota|$-tuplewise independence is equivalent to mutual
independence under `μ`. -/
theorem isTuplewiseIndepFun_card_iff_iIndepFun [Fintype ι] {X : ∀ i, Ω → β i} {μ : Measure Ω} :
    IsTuplewiseIndepFun (Fintype.card ι) X μ ↔ iIndepFun X μ :=
  ⟨IsTuplewiseIndepFun.iIndepFun_of_card, fun h ↦ h.isTuplewiseIndepFun (Fintype.card ι)⟩

/-- On a finite index type `ι`, $K$-tuplewise independence holds vacuously whenever
`Fintype.card ι < K`, since no `Finset ι` has cardinality `K`. -/
theorem isTuplewiseIndepFun_of_card_lt [Fintype ι] {K : ℕ} {X : ∀ i, Ω → β i} {μ : Measure Ω}
    (hK : Fintype.card ι < K) : IsTuplewiseIndepFun K X μ :=
  fun s hs ↦ absurd (hs ▸ s.card_le_univ) (not_le_of_gt hK)

/-- Whenever `ι` admits at least one subset of cardinality `K`, $K$-tuplewise independence of `X`
under `μ` forces `μ` to be a probability measure. -/
theorem IsTuplewiseIndepFun.isProbabilityMeasure_of_exists_finset {K : ℕ} {X : ∀ i, Ω → β i}
    {μ : Measure Ω} (h : IsTuplewiseIndepFun K X μ) (hs : ∃ s : Finset ι, s.card = K) :
    IsProbabilityMeasure μ := by
  obtain ⟨s, rfl⟩ := hs; exact (h.iIndepFun_finset rfl).isProbabilityMeasure

/-- On a probability space, every indexed family of maps is $0$-tuplewise independent. -/
theorem isTuplewiseIndepFun_zero (X : ∀ i, Ω → β i) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsTuplewiseIndepFun 0 X μ := by
  intro s hs
  have : Subsingleton s := by rw [Finset.card_eq_zero] at hs; subst hs; infer_instance
  exact iIndepFun.of_subsingleton

/-- $0$-tuplewise independence of `X` under `μ` is equivalent to `μ` being a probability measure. -/
theorem isTuplewiseIndepFun_zero_iff {X : ∀ i, Ω → β i} {μ : Measure Ω} :
    IsTuplewiseIndepFun 0 X μ ↔ IsProbabilityMeasure μ :=
  ⟨fun h ↦ h.isProbabilityMeasure_of_exists_finset ⟨∅, Finset.card_empty⟩,
    fun _ ↦ isTuplewiseIndepFun_zero X μ⟩

/-- On a probability space, every indexed family of maps is $1$-tuplewise independent. -/
theorem isTuplewiseIndepFun_one (X : ∀ i, Ω → β i) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsTuplewiseIndepFun 1 X μ := by
  intro s hs
  have : Subsingleton s :=
    ⟨fun a b ↦ Subtype.ext (Finset.card_le_one.mp hs.le a.val a.property b.val b.property)⟩
  exact iIndepFun.of_subsingleton

/-- $K$-tuplewise independence is preserved under precomposition by an injective index map
`g : κ → ι`. -/
theorem IsTuplewiseIndepFun.precomp {K : ℕ} {κ : Type*} {X : ∀ i, Ω → β i} {μ : Measure Ω}
    {g : κ → ι} (hg : Function.Injective g) (h : IsTuplewiseIndepFun K X μ) :
    IsTuplewiseIndepFun K (fun k ↦ X (g k)) μ := by
  intro s hs; classical
  have ht : (s.image g).card = K := by rw [Finset.card_image_of_injective s hg, hs]
  exact (h.iIndepFun_finset ht).precomp
    (g := fun k : s ↦ (⟨g k.val, Finset.mem_image_of_mem g k.property⟩ : s.image g))
    (fun _ _ hab ↦ Subtype.ext (hg (congrArg (fun x : s.image g ↦ x.val) hab)))

/-- $K$-tuplewise independence is preserved under coordinatewise measurable postcomposition
`g : ∀ i, β i → γ i`. -/
theorem IsTuplewiseIndepFun.comp {K : ℕ} {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    {X : ∀ i, Ω → β i} {μ : Measure Ω} (h : IsTuplewiseIndepFun K X μ)
    (g : ∀ i, β i → γ i) (hg : ∀ i, Measurable (g i)) :
    IsTuplewiseIndepFun K (fun i ↦ g i ∘ X i) μ :=
  fun _ hs ↦ (h.iIndepFun_finset hs).comp (fun i ↦ g i) (fun i ↦ hg i)

/-- $K$-tuplewise independence is preserved under coordinatewise almost-everywhere measurable
postcomposition `g : ∀ i, β i → γ i`. -/
theorem IsTuplewiseIndepFun.comp₀ {K : ℕ} {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    {X : ∀ i, Ω → β i} {μ : Measure Ω} (h : IsTuplewiseIndepFun K X μ)
    (g : ∀ i, β i → γ i) (hX : ∀ i, AEMeasurable (X i) μ)
    (hg : ∀ i, AEMeasurable (g i) (μ.map (X i))) :
    IsTuplewiseIndepFun K (fun i ↦ g i ∘ X i) μ :=
  fun _ hs ↦ (h.iIndepFun_finset hs).comp₀ (fun i ↦ g i) (fun i ↦ hX i) (fun i ↦ hg i)

/-- $K$-tuplewise independence is invariant under coordinatewise measurable equivalences
`e : ∀ i, β i ≃ᵐ γ i`. -/
theorem isTuplewiseIndepFun_comp_measurableEquiv {K : ℕ} {γ : ι → Type*}
    [∀ i, MeasurableSpace (γ i)] {X : ∀ i, Ω → β i} {μ : Measure Ω} (e : ∀ i, β i ≃ᵐ γ i) :
    IsTuplewiseIndepFun K (fun i ↦ e i ∘ X i) μ ↔ IsTuplewiseIndepFun K X μ :=
  ⟨fun h ↦ by
      simpa [Function.comp_def] using h.comp (fun i ↦ (e i).symm) (fun i ↦ (e i).symm.measurable),
    fun h ↦ h.comp (fun i ↦ e i) (fun i ↦ (e i).measurable)⟩

/-- $K$-tuplewise independence is invariant under coordinatewise `μ`-almost-everywhere equality. -/
theorem isTuplewiseIndepFun_congr {K : ℕ} {X Y : ∀ i, Ω → β i} {μ : Measure Ω}
    (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    IsTuplewiseIndepFun K X μ ↔ IsTuplewiseIndepFun K Y μ := by
  simp only [isTuplewiseIndepFun_iff]
  exact forall₂_congr fun s _ ↦ iIndepFun_congr fun i : s ↦ hXY i

/-- Forward transport of $K$-tuplewise independence along coordinatewise `μ`-almost-everywhere
equality. -/
theorem IsTuplewiseIndepFun.congr {K : ℕ} {X Y : ∀ i, Ω → β i} {μ : Measure Ω}
    (h : IsTuplewiseIndepFun K X μ) (hXY : ∀ i, X i =ᵐ[μ] Y i) : IsTuplewiseIndepFun K Y μ :=
  (isTuplewiseIndepFun_congr hXY).mp h

/-- $K$-tuplewise independence is invariant under reindexing by an equivalence `e : κ ≃ ι`. -/
theorem isTuplewiseIndepFun_precomp_equiv {K : ℕ} {κ : Type*} {X : ∀ i, Ω → β i}
    {μ : Measure Ω} (e : κ ≃ ι) :
    IsTuplewiseIndepFun K (fun k ↦ X (e k)) μ ↔ IsTuplewiseIndepFun K X μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.precomp e.injective⟩
  have hcast : ∀ {j i : ι} (hj : j = i), Measurable (cast (congrArg β hj)) := by
    rintro j _ rfl; exact measurable_id
  have happ : ∀ {j i : ι} (hj : j = i) (ω : Ω), cast (congrArg β hj) (X j ω) = X i ω := by
    rintro j _ rfl _; rfl
  exact ((h.precomp e.symm.injective).comp (fun i ↦ cast (congrArg β (e.apply_symm_apply i)))
    (fun i ↦ hcast (e.apply_symm_apply i))).congr
    fun i ↦ Filter.Eventually.of_forall (happ (e.apply_symm_apply i))

/-- If `X` is $K$-tuplewise independent under `μ` and `s ⊆ t` are finite subsets of `ι` with
`t.card = K`, then `(X i)_{i ∈ s}` is mutually independent under `μ`. -/
theorem IsTuplewiseIndepFun.iIndepFun_of_subset {K : ℕ} {X : ∀ i, Ω → β i} {μ : Measure Ω}
    (h : IsTuplewiseIndepFun K X μ) {s t : Finset ι} (hst : s ⊆ t) (ht : t.card = K) :
    iIndepFun (fun i : s ↦ X i) μ :=
  (h.iIndepFun_finset ht).precomp (g := fun i : s ↦ (⟨i.val, hst i.property⟩ : t))
    (fun _ _ hab ↦ Subtype.ext (congrArg (fun x : t ↦ x.val) hab))

/-- Finite-intersection preimage factorization on any `K`-element index subset `s : Finset ι` under
$K$-tuplewise independence. -/
theorem IsTuplewiseIndepFun.measure_inter_preimage_eq_mul {K : ℕ} {X : ∀ i, Ω → β i}
    {μ : Measure Ω} (h : IsTuplewiseIndepFun K X μ) {s : Finset ι} (hs : s.card = K)
    {sets : ∀ i, Set (β i)} (hsets : ∀ i ∈ s, MeasurableSet (sets i)) :
    μ (⋂ i ∈ s, X i ⁻¹' sets i) = ∏ i ∈ s, μ (X i ⁻¹' sets i) := by
  have hsub := (h.iIndepFun_finset hs).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i : s ↦ sets i) (fun i _ ↦ hsets i.val i.property)
  have hinter : (⋂ i ∈ (Finset.univ : Finset s), X i.val ⁻¹' sets i.val) =
      ⋂ i ∈ s, X i ⁻¹' sets i := by ext; simp
  rwa [hinter, Finset.prod_coe_sort s (fun i ↦ μ (X i ⁻¹' sets i))] at hsub

/-- Downward monotonicity of tuplewise independence: if every finite subset of `ι` of cardinality
`K'` extends to a finite subset of cardinality `K`, then $K$-tuplewise independence implies
$K'$-tuplewise independence. -/
theorem IsTuplewiseIndepFun.mono_of_forall_exists_superset {K' K : ℕ} {X : ∀ i, Ω → β i}
    {μ : Measure Ω} (h : IsTuplewiseIndepFun K X μ)
    (hext : ∀ s : Finset ι, s.card = K' → ∃ t : Finset ι, s ⊆ t ∧ t.card = K) :
    IsTuplewiseIndepFun K' X μ :=
  fun s hs ↦ let ⟨_, hst, ht⟩ := hext s hs; h.iIndepFun_of_subset hst ht

/-- On a finite index type `ι`, if `K' ≤ K ≤ Fintype.card ι`, then $K$-tuplewise independence
implies $K'$-tuplewise independence. -/
theorem IsTuplewiseIndepFun.mono_of_le_card {K' K : ℕ} [Fintype ι] {X : ∀ i, Ω → β i}
    {μ : Measure Ω} (h : IsTuplewiseIndepFun K X μ) (hK' : K' ≤ K) (hK : K ≤ Fintype.card ι) :
    IsTuplewiseIndepFun K' X μ :=
  h.mono_of_forall_exists_superset fun _ hs ↦ Finset.exists_superset_card_eq (by omega) hK

/-- On an infinite index type `ι`, if `K' ≤ K`, then $K$-tuplewise independence implies
$K'$-tuplewise independence. -/
theorem IsTuplewiseIndepFun.mono_of_infinite {K' K : ℕ} [Infinite ι] {X : ∀ i, Ω → β i}
    {μ : Measure Ω} (h : IsTuplewiseIndepFun K X μ) (hK' : K' ≤ K) :
    IsTuplewiseIndepFun K' X μ :=
  h.mono_of_forall_exists_superset fun s hs ↦ Infinite.exists_superset_card_eq s K (by omega)

private lemma iIndepFun_pair_of_indepFun {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ∀ i, Ω → β i} {s : Finset ι} {i j : ι} (hij : i ≠ j)
    (hi : i ∈ s) (hj : j ∈ s) (hs : ∀ k ∈ s, k = i ∨ k = j) (h : IndepFun (X i) (X j) μ) :
    iIndepFun (fun k : s ↦ X k) μ := by
  classical
  rw [iIndepFun_iff]; intro t f hf
  let a : s := ⟨i, hi⟩
  let b : s := ⟨j, hj⟩
  have hab : a ≠ b := fun h_eq ↦ hij (congrArg Subtype.val h_eq)
  have huniv : ∀ x : s, x = a ∨ x = b := fun ⟨k, hk⟩ ↦
    (hs k hk).imp (Subtype.ext ·) (Subtype.ext ·)
  by_cases ha : a ∈ t <;> by_cases hb : b ∈ t
  · have ht : t = {a, b} := Finset.ext fun x ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ huniv x, by rintro (rfl | rfl) <;> assumption⟩
    rw [ht, Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_pair hab]
    exact (Indep_iff _ _ _).mp ((IndepFun_iff_Indep _ _ _).mp h) (f a) (f b)
      (hf a (by simp [ht])) (hf b (by simp [ht]))
  · have ht : t = {a} := Finset.ext fun x ↦
      ⟨fun hx ↦ Finset.mem_singleton.mpr ((huniv x).resolve_right fun hxb ↦ hb (hxb ▸ hx)),
        fun hx ↦ Finset.mem_singleton.mp hx ▸ ha⟩
    simp [ht]
  · have ht : t = {b} := Finset.ext fun x ↦
      ⟨fun hx ↦ Finset.mem_singleton.mpr ((huniv x).resolve_left fun hxa ↦ ha (hxa ▸ hx)),
        fun hx ↦ Finset.mem_singleton.mp hx ▸ hb⟩
    simp [ht]
  · have ht : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (huniv x).elim (fun hxa ↦ ha (hxa ▸ hx)) (fun hxb ↦ hb (hxb ▸ hx))
    simp [ht]

/-- $2$-tuplewise independence implies pairwise binary independence `IndepFun (X i) (X j) μ` for
all `i ≠ j` (without requiring a prior probability-measure hypothesis on `μ`). -/
theorem IsTuplewiseIndepFun.pairwise_indepFun {X : ∀ i, Ω → β i} {μ : Measure Ω}
    (h : IsTuplewiseIndepFun 2 X μ) : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ) := by
  classical
  intro i j hij
  have hij' : (⟨i, Finset.mem_insert_self i {j}⟩ : ({i, j} : Finset ι)) ≠
      ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ :=
    fun h_eq ↦ hij (congrArg Subtype.val h_eq)
  exact (h.iIndepFun_finset (Finset.card_pair hij)).indepFun hij'

/-- On a probability space, $2$-tuplewise independence (`ProbabilityTheory.IsTuplewiseIndepFun`) is
equivalent to pairwise independence (`Pairwise` with `ProbabilityTheory.IndepFun`). -/
theorem isTuplewiseIndepFun_two_iff {X : ∀ i, Ω → β i} {μ : Measure Ω} [IsProbabilityMeasure μ] :
    IsTuplewiseIndepFun 2 X μ ↔ Pairwise (fun i j ↦ IndepFun (X i) (X j) μ) := by
  classical
  refine ⟨IsTuplewiseIndepFun.pairwise_indepFun, fun h s hs ↦ ?_⟩
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
  exact iIndepFun_pair_of_indepFun hij (Finset.mem_insert_self i {j})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) (fun k hk ↦ by simpa using hk) (h hij)

end HierarchyAndClosure

/-! ### Boolean singleton criterion and Bernstein's exclusive-or separation -/

section BernsteinTriple

private lemma set_bool_cases (s : Set Bool) : s = ∅ ∨ (∃ b, s = {b}) ∨ s = Set.univ := by
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · exact Or.inr (Or.inr (Set.ext fun x ↦ by cases x <;> simp [hf, ht]))
  · exact Or.inr (Or.inl ⟨false, Set.ext fun x ↦ by cases x <;> simp [hf, ht]⟩)
  · exact Or.inr (Or.inl ⟨true, Set.ext fun x ↦ by cases x <;> simp [hf, ht]⟩)
  · exact Or.inl (Set.ext fun x ↦ by cases x <;> simp [hf, ht])

/-- On a probability space `(Ω, μ)`, two Boolean random variables `f, g : Ω → Bool` are independent
if and only if every joint singleton preimage factors as
`μ (f ⁻¹' {b₁} ∩ g ⁻¹' {b₂}) = μ (f ⁻¹' {b₁}) * μ (g ⁻¹' {b₂})`. -/
theorem indepFun_bool_iff_singleton {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → Bool} :
    IndepFun f g μ ↔
      ∀ b₁ b₂ : Bool, μ (f ⁻¹' {b₁} ∩ g ⁻¹' {b₂}) = μ (f ⁻¹' {b₁}) * μ (g ⁻¹' {b₂}) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  refine ⟨fun h b₁ b₂ ↦ h {b₁} {b₂} trivial trivial, fun h s t _ _ ↦ ?_⟩
  rcases set_bool_cases s with rfl | ⟨b₁, rfl⟩ | rfl
  · simp
  · rcases set_bool_cases t with rfl | ⟨b₂, rfl⟩ | rfl
    · simp
    · exact h b₁ b₂
    · simp only [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one]
  · simp only [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul]

/-- On a probability space `(Ω, μ)`, two Boolean random variables `f, g : Ω → Bool` are independent
whenever each singleton preimage has measure `2⁻¹` and each joint singleton preimage
`f ⁻¹' {b₁} ∩ g ⁻¹' {b₂}` has measure `4⁻¹`. -/
theorem indepFun_bool_of_singleton {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → Bool}
    (hf : ∀ b, μ (f ⁻¹' {b}) = (2 : ℝ≥0∞)⁻¹) (hg : ∀ b, μ (g ⁻¹' {b}) = (2 : ℝ≥0∞)⁻¹)
    (hfg : ∀ b₁ b₂, μ (f ⁻¹' {b₁} ∩ g ⁻¹' {b₂}) = (4 : ℝ≥0∞)⁻¹) : IndepFun f g μ := by
  have h24 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  exact indepFun_bool_iff_singleton.mpr fun b₁ b₂ ↦ by rw [hfg, hf, hg, h24]

/-- The uniform two-coin probability measure on `Bool × Bool`, assigning mass `4⁻¹` (`1 / 4`) to
each of `(false, false)`, `(false, true)`, `(true, false)`, and `(true, true)`. -/
noncomputable def bernsteinTwoCoinMeasure : Measure (Bool × Bool) :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac (false, false) + Measure.dirac (false, true) +
    Measure.dirac (true, false) + Measure.dirac (true, true))

/-- Definitional expansion of `ProbabilityTheory.bernsteinTwoCoinMeasure`. -/
lemma bernsteinTwoCoinMeasure_def :
    bernsteinTwoCoinMeasure =
      (4 : ℝ≥0∞)⁻¹ • (Measure.dirac (false, false) + Measure.dirac (false, true) +
        Measure.dirac (true, false) + Measure.dirac (true, true)) := by rfl

/-- Explicit indicator evaluation of `ProbabilityTheory.bernsteinTwoCoinMeasure` on a subset
`s : Set (Bool × Bool)`. -/
@[simp, grind =]
lemma bernsteinTwoCoinMeasure_apply (s : Set (Bool × Bool)) :
    bernsteinTwoCoinMeasure s = (4 : ℝ≥0∞)⁻¹ *
      (s.indicator 1 (false, false) + s.indicator 1 (false, true) +
        s.indicator 1 (true, false) + s.indicator 1 (true, true)) := by
  simp only [bernsteinTwoCoinMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_add, Pi.add_apply, Measure.dirac_apply]

/-- Each singleton atom `{ω}` in `Bool × Bool` has measure `4⁻¹` under
`ProbabilityTheory.bernsteinTwoCoinMeasure`. -/
theorem bernsteinTwoCoinMeasure_singleton (ω : Bool × Bool) :
    bernsteinTwoCoinMeasure {ω} = (4 : ℝ≥0∞)⁻¹ := by
  rcases ω with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp

/-- The uniform two-coin measure `ProbabilityTheory.bernsteinTwoCoinMeasure` is a probability
measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureBernsteinTwoCoinMeasure :
    IsProbabilityMeasure bernsteinTwoCoinMeasure := by
  constructor
  rw [bernsteinTwoCoinMeasure_apply]; simp only [Set.indicator_univ, Pi.one_apply]
  have h4 : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 := by norm_num
  rw [h4]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Bernstein's three-variable Boolean exclusive-or family on `Bool × Bool`: the first coin `ω.1`,
the second coin `ω.2`, and their exclusive-or `bne ω.1 ω.2`. -/
def xorTriple : Fin 3 → (Bool × Bool) → Bool
  | 0 => Prod.fst
  | 1 => Prod.snd
  | 2 => fun ω ↦ bne ω.1 ω.2

/-- Evaluation of `ProbabilityTheory.xorTriple` at index `0`. -/
@[simp, grind =]
lemma xorTriple_zero (ω : Bool × Bool) : xorTriple 0 ω = ω.1 := by rfl

/-- Evaluation of `ProbabilityTheory.xorTriple` at index `1`. -/
@[simp, grind =]
lemma xorTriple_one (ω : Bool × Bool) : xorTriple 1 ω = ω.2 := by rfl

/-- Evaluation of `ProbabilityTheory.xorTriple` at index `2`. -/
@[simp, grind =]
lemma xorTriple_two (ω : Bool × Bool) : xorTriple 2 ω = bne ω.1 ω.2 := by rfl

/-- Definitional case split of `ProbabilityTheory.xorTriple`. -/
lemma xorTriple_def (i : Fin 3) (ω : Bool × Bool) :
    xorTriple i ω = match i with | 0 => ω.1 | 1 => ω.2 | 2 => bne ω.1 ω.2 := by fin_cases i <;> rfl

/-- Every coordinate of `ProbabilityTheory.xorTriple` is measurable. -/
@[fun_prop]
lemma measurable_xorTriple (i : Fin 3) : Measurable (xorTriple i) :=
  measurable_of_countable (xorTriple i)

/-- Under `ProbabilityTheory.bernsteinTwoCoinMeasure`, each coordinate of
`ProbabilityTheory.xorTriple` assigns measure `2⁻¹` (`1 / 2`) to every singleton `{b}`. -/
theorem bernsteinTwoCoinMeasure_xorTriple_singleton (i : Fin 3) (b : Bool) :
    bernsteinTwoCoinMeasure (xorTriple i ⁻¹' {b}) = (2 : ℝ≥0∞)⁻¹ := by
  rw [bernsteinTwoCoinMeasure_apply]
  have h24 : (4 : ℝ≥0∞)⁻¹ * (1 + 1) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  fin_cases i <;> cases b <;> simp [h24]

/-- Under `ProbabilityTheory.bernsteinTwoCoinMeasure`, any two distinct coordinates `i ≠ j` of
`ProbabilityTheory.xorTriple` assign measure `4⁻¹` (`1 / 4`) to every joint singleton preimage. -/
theorem bernsteinTwoCoinMeasure_xorTriple_inter_singleton {i j : Fin 3} (hij : i ≠ j)
    (b₁ b₂ : Bool) :
    bernsteinTwoCoinMeasure (xorTriple i ⁻¹' {b₁} ∩ xorTriple j ⁻¹' {b₂}) = (4 : ℝ≥0∞)⁻¹ := by
  rw [bernsteinTwoCoinMeasure_apply]
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Bernstein's three-variable family `ProbabilityTheory.xorTriple` is $2$-tuplewise (pairwise)
independent under `ProbabilityTheory.bernsteinTwoCoinMeasure`. -/
theorem isTuplewiseIndepFun_two_xorTriple :
    IsTuplewiseIndepFun 2 xorTriple bernsteinTwoCoinMeasure :=
  isTuplewiseIndepFun_two_iff.mpr fun i j hij ↦
    indepFun_bool_of_singleton (bernsteinTwoCoinMeasure_xorTriple_singleton i)
      (bernsteinTwoCoinMeasure_xorTriple_singleton j)
      (bernsteinTwoCoinMeasure_xorTriple_inter_singleton hij)

/-- Any two distinct coordinates of `ProbabilityTheory.xorTriple` are independent under
`ProbabilityTheory.bernsteinTwoCoinMeasure`. -/
theorem pairwise_indepFun_xorTriple :
    Pairwise (fun i j ↦ IndepFun (xorTriple i) (xorTriple j) bernsteinTwoCoinMeasure) :=
  isTuplewiseIndepFun_two_xorTriple.pairwise_indepFun

/-- Bernstein's three-variable family `ProbabilityTheory.xorTriple` is not mutually independent
under `ProbabilityTheory.bernsteinTwoCoinMeasure`. -/
theorem not_iIndepFun_xorTriple : ¬ iIndepFun xorTriple bernsteinTwoCoinMeasure := by
  intro h
  have h_inter := h.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ ↦ {true}) (fun _ _ ↦ trivial)
  have h_lhs : (⋂ i ∈ (Finset.univ : Finset (Fin 3)), xorTriple i ⁻¹' {true}) = ∅ := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_iInter, Finset.mem_univ, forall_const, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hω; have h0 : ω₁ = true := hω 0; have h1 : ω₂ = true := hω 1
    have h2 : bne ω₁ ω₂ = true := hω 2; subst h0 h1; exact Bool.false_ne_true h2
  rw [h_lhs, measure_empty, Fin.prod_univ_three] at h_inter
  simp only [bernsteinTwoCoinMeasure_xorTriple_singleton] at h_inter
  exact (by norm_num : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ≠ 0) h_inter.symm

/-- Bernstein's three-variable family `ProbabilityTheory.xorTriple` is not $3$-tuplewise
independent under `ProbabilityTheory.bernsteinTwoCoinMeasure`. -/
theorem not_isTuplewiseIndepFun_three_xorTriple :
    ¬ IsTuplewiseIndepFun 3 xorTriple bernsteinTwoCoinMeasure :=
  fun h ↦ not_iIndepFun_xorTriple (IsTuplewiseIndepFun.iIndepFun_of_card (by simpa using h))

/-- Packaged `[Nontrivial]` separation witness at $K = 2$: there exist a nontrivial probability
space `(Ω, μ)` and a three-variable Boolean family `X : Fin 3 → Ω → Bool` that is $2$-tuplewise
(pairwise) independent under `μ`, yet neither $3$-tuplewise independent nor mutually independent
under `μ`. -/
theorem exists_isTuplewiseIndepFun_two_not_three :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (X : Fin 3 → Ω → Bool),
      IsTuplewiseIndepFun 2 X μ ∧ ¬ IsTuplewiseIndepFun 3 X μ ∧ ¬ iIndepFun X μ :=
  ⟨Bool × Bool, inferInstance, inferInstance, bernsteinTwoCoinMeasure, inferInstance, xorTriple,
    isTuplewiseIndepFun_two_xorTriple, not_isTuplewiseIndepFun_three_xorTriple,
    not_iIndepFun_xorTriple⟩

end BernsteinTriple

/-! ### Rademacher product measure and $(K + 1)$-variable parity separation -/

section RademacherParity

private lemma iIndepFun_of_map_eq_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω → β i} {Φ : Ω → Ω} (hΦ : Measurable Φ) (hmap : μ.map Φ = μ)
    (hf : ∀ i, Measurable (f i)) (hind : iIndepFun (fun i ↦ f i ∘ Φ) μ) : iIndepFun f μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have h_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf i (hsets i hi)
  have h_pre : Φ ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) = ⋂ i ∈ S, (f i ∘ Φ) ⁻¹' sets i := by ext; simp
  calc μ (⋂ i ∈ S, f i ⁻¹' sets i)
      = (μ.map Φ) (⋂ i ∈ S, f i ⁻¹' sets i) := by rw [hmap]
    _ = μ (⋂ i ∈ S, (f i ∘ Φ) ⁻¹' sets i) := by rw [Measure.map_apply hΦ h_inter, h_pre]
    _ = ∏ i ∈ S, μ ((f i ∘ Φ) ⁻¹' sets i) := hind S hsets
    _ = ∏ i ∈ S, μ (f i ⁻¹' sets i) := Finset.prod_congr rfl fun i hi ↦ by
        rw [Set.preimage_comp, ← Measure.map_apply hΦ (hf i (hsets i hi)), hmap]

private lemma rademacherMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    TauCeti.Probability.rademacherMeasure s =
      (2 : ℝ≥0∞)⁻¹ * (s.indicator 1 (-1 : ℝ) + s.indicator 1 (1 : ℝ)) := by
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat, one_div]
  rw [TauCeti.Probability.rademacherMeasure_eq]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ hs, ENNReal.smul_def, smul_eq_mul, hcoe, mul_add]

/-- The $K$-fold symmetric Rademacher product probability measure
`Measure.pi fun _ : Fin K ↦ TauCeti.Probability.rademacherMeasure` on `Fin K → ℝ`. -/
noncomputable def rademacherTupleMeasure (K : ℕ) : Measure (Fin K → ℝ) :=
  Measure.pi fun _ : Fin K ↦ TauCeti.Probability.rademacherMeasure

/-- Definitional expansion of `ProbabilityTheory.rademacherTupleMeasure`. -/
lemma rademacherTupleMeasure_def (K : ℕ) :
    rademacherTupleMeasure K =
      Measure.pi fun _ : Fin K ↦ TauCeti.Probability.rademacherMeasure := by rfl

/-- Evaluation of `ProbabilityTheory.rademacherTupleMeasure` on a product cylinder
`Set.univ.pi s ⊆ (Fin K → ℝ)`. -/
@[simp, grind =]
lemma rademacherTupleMeasure_pi (K : ℕ) (s : Fin K → Set ℝ) :
    rademacherTupleMeasure K (Set.univ.pi s) =
      ∏ j : Fin K, TauCeti.Probability.rademacherMeasure (s j) := by
  rw [rademacherTupleMeasure_def, Measure.pi_pi]

/-- For every $K \in \mathbb{N}$, `ProbabilityTheory.rademacherTupleMeasure` is a Borel probability
measure on `Fin K → ℝ`. -/
instance instIsProbabilityMeasureRademacherTupleMeasure (K : ℕ) :
    IsProbabilityMeasure (rademacherTupleMeasure K) := by
  rw [rademacherTupleMeasure_def]; infer_instance

/-- Under `ProbabilityTheory.rademacherTupleMeasure`, the $K$ coordinate projections
`fun ω ↦ ω j` (`j : Fin K`) are mutually independent. -/
theorem iIndepFun_eval_rademacherTupleMeasure (K : ℕ) :
    iIndepFun (fun (j : Fin K) (ω : Fin K → ℝ) ↦ ω j) (rademacherTupleMeasure K) := by
  rw [rademacherTupleMeasure_def]; exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Under `ProbabilityTheory.rademacherTupleMeasure`, each coordinate projection `fun ω ↦ ω j` has
marginal law `TauCeti.Probability.rademacherMeasure`. -/
theorem map_eval_rademacherTupleMeasure {K : ℕ} (j : Fin K) :
    (rademacherTupleMeasure K).map (fun ω ↦ ω j) = TauCeti.Probability.rademacherMeasure := by
  rw [rademacherTupleMeasure_def]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin K ↦ TauCeti.Probability.rademacherMeasure) j).map_eq

/-- The $(K + 1)$-variable Rademacher parity family on `Fin K → ℝ`: the first $K$ variables are the
coordinate projections `ω ↦ ω j` (`j : Fin K`), and the last variable is the total coordinate
product `ω ↦ ∏ j : Fin K, ω j`. -/
def rademacherParityFamily (K : ℕ) : Fin (K + 1) → (Fin K → ℝ) → ℝ :=
  Fin.lastCases (fun ω ↦ ∏ j : Fin K, ω j) (fun j ω ↦ ω j)

/-- Definitional expansion of `ProbabilityTheory.rademacherParityFamily`. -/
lemma rademacherParityFamily_def (K : ℕ) :
    rademacherParityFamily K = Fin.lastCases (fun ω ↦ ∏ j : Fin K, ω j) (fun j ω ↦ ω j) := by rfl

/-- Evaluation of `ProbabilityTheory.rademacherParityFamily` at `j.castSucc`. -/
@[simp, grind =]
lemma rademacherParityFamily_castSucc {K : ℕ} (j : Fin K) (ω : Fin K → ℝ) :
    rademacherParityFamily K j.castSucc ω = ω j := by simp [rademacherParityFamily_def]

/-- Evaluation of `ProbabilityTheory.rademacherParityFamily` at `Fin.last K`. -/
@[simp, grind =]
lemma rademacherParityFamily_last {K : ℕ} (ω : Fin K → ℝ) :
    rademacherParityFamily K (Fin.last K) ω = ∏ j : Fin K, ω j := by
  simp [rademacherParityFamily_def]

/-- Every coordinate of `ProbabilityTheory.rademacherParityFamily` is measurable. -/
@[fun_prop]
lemma measurable_rademacherParityFamily {K : ℕ} (i : Fin (K + 1)) :
    Measurable (rademacherParityFamily K i) := by
  refine Fin.lastCases ?_ ?_ i
  · rw [funext rademacherParityFamily_last]; fun_prop
  · intro j; rw [funext (rademacherParityFamily_castSucc j)]; fun_prop

private def signConfig {K : ℕ} (v : Fin K → Bool) (j : Fin K) : ℝ := if v j then -1 else 1

private lemma signConfig_apply {K : ℕ} (v : Fin K → Bool) (j : Fin K) :
    signConfig v j = if v j then -1 else 1 := by rfl

private lemma signConfig_injective {K : ℕ} : Function.Injective (@signConfig K) := by
  intro u v huv; ext j; have hj := congrFun huv j
  cases huj : u j <;> cases hvj : v j <;>
    simp only [signConfig_apply, huj, hvj, Bool.false_eq_true, ↓reduceIte] at hj ⊢
  all_goals norm_num at hj

private lemma prod_signConfig_eq_one_or_neg_one {K : ℕ} (v : Fin K → Bool) (s : Finset (Fin K)) :
    ∏ j ∈ s, signConfig v j = 1 ∨ ∏ j ∈ s, signConfig v j = -1 := by
  classical
  induction s using Finset.induction with
  | empty => exact Or.inl Finset.prod_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_val : signConfig v a = 1 ∨ signConfig v a = -1 := by
      cases hv : v a <;> simp [signConfig_apply, hv]
    rcases ha_val with h1 | h1 <;> rcases ih with h2 | h2 <;> (rw [h1, h2]; norm_num)

private lemma rademacherTupleMeasure_eq_sum (K : ℕ) :
    rademacherTupleMeasure K =
      ((2 : ℝ≥0∞)⁻¹) ^ K • ∑ v : Fin K → Bool, Measure.dirac (signConfig v) := by
  rw [rademacherTupleMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  have h_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Measure.dirac_apply' _ h_meas, smul_eq_mul]
  have h_ind : ∀ v : Fin K → Bool,
      (Set.univ.pi s).indicator (1 : (Fin K → ℝ) → ℝ≥0∞) (signConfig v) =
        ∏ j : Fin K, (s j).indicator 1 (signConfig v j) := fun v ↦ by
    by_cases hv : ∀ j, signConfig v j ∈ s j
    · rw [Set.indicator_of_mem (by simpa using hv), Finset.prod_eq_one fun j _ ↦
        Set.indicator_of_mem (hv j) 1]; rfl
    · push Not at hv; obtain ⟨j₀, hj₀⟩ := hv
      rw [Set.indicator_of_notMem (by simpa using ⟨j₀, hj₀⟩)]
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ 1)).symm
  simp_rw [h_ind, signConfig_apply]
  rw [← (Fintype.prod_sum fun (j : Fin K) (b : Bool) ↦
    (s j).indicator (1 : ℝ → ℝ≥0∞) (if b then -1 else 1))]
  have h_pow : ((2 : ℝ≥0∞)⁻¹) ^ K = ∏ _ : Fin K, (2 : ℝ≥0∞)⁻¹ := by simp
  rw [h_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [rademacherMeasure_apply (hs j), Fintype.sum_bool]; simp [add_comm]

private def rademacherParitySwap {K : ℕ} (j₀ : Fin K) (ω : Fin K → ℝ) : Fin K → ℝ :=
  Function.update ω j₀ (∏ j : Fin K, ω j)

private lemma rademacherParitySwap_def {K : ℕ} (j₀ : Fin K) :
    @rademacherParitySwap K j₀ = fun ω ↦ Function.update ω j₀ (∏ j : Fin K, ω j) := rfl

private noncomputable def boolParityUpdate {K : ℕ} (j₀ : Fin K) (v : Fin K → Bool) :
    Fin K → Bool := Function.update v j₀ (decide (∏ j : Fin K, signConfig v j = -1))

private lemma signConfig_boolParityUpdate {K : ℕ} (j₀ : Fin K) (v : Fin K → Bool) :
    signConfig (boolParityUpdate j₀ v) = rademacherParitySwap j₀ (signConfig v) := by
  ext j; by_cases hj : j = j₀
  · subst hj
    have h_lhs : signConfig (boolParityUpdate j v) j =
        if decide (∏ r : Fin K, signConfig v r = -1) then -1 else 1 := by
      simp [signConfig_apply, boolParityUpdate]
    rw [h_lhs, show rademacherParitySwap j (signConfig v) j = ∏ r : Fin K, signConfig v r by
      simp [rademacherParitySwap]]
    rcases prod_signConfig_eq_one_or_neg_one v Finset.univ with hp | hp <;> rw [hp] <;> norm_num
  · simp [signConfig_apply, boolParityUpdate, rademacherParitySwap, Function.update_of_ne hj]

private lemma prod_rademacherParitySwap_signConfig {K : ℕ} (j₀ : Fin K) (v : Fin K → Bool) :
    ∏ r : Fin K, rademacherParitySwap j₀ (signConfig v) r = signConfig v j₀ := by
  rw [rademacherParitySwap, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
    Function.update_self]
  have h_er : ∏ x ∈ Finset.univ.erase j₀,
      Function.update (signConfig v) j₀ (∏ u : Fin K, signConfig v u) x =
        ∏ x ∈ Finset.univ.erase j₀, signConfig v x :=
    Finset.prod_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [h_er, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hsq : (∏ x ∈ Finset.univ.erase j₀, signConfig v x) ^ 2 = 1 := by
    rcases prod_signConfig_eq_one_or_neg_one v (Finset.univ.erase j₀) with h1 | h1 <;>
      (rw [h1]; norm_num)
  linear_combination signConfig v j₀ * hsq

private lemma boolParityUpdate_involutive {K : ℕ} (j₀ : Fin K) :
    Function.Involutive (@boolParityUpdate K j₀) := by
  intro v; apply signConfig_injective
  rw [signConfig_boolParityUpdate, signConfig_boolParityUpdate]; ext j
  by_cases hj : j = j₀
  · subst hj; simp only [rademacherParitySwap, Function.update_self]
    exact prod_rademacherParitySwap_signConfig j v
  · simp [rademacherParitySwap, Function.update_of_ne hj]

private lemma measurable_rademacherParitySwap {K : ℕ} (j₀ : Fin K) :
    Measurable (@rademacherParitySwap K j₀) := by
  rw [rademacherParitySwap_def]
  fun_prop

private lemma map_rademacherParitySwap {K : ℕ} (j₀ : Fin K) :
    (rademacherTupleMeasure K).map (rademacherParitySwap j₀) = rademacherTupleMeasure K := by
  have h_meas := measurable_rademacherParitySwap j₀
  ext s hs; rw [Measure.map_apply h_meas hs, rademacherTupleMeasure_eq_sum]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (h_meas hs), smul_eq_mul]
  congr 1
  have h_pre : ∀ v : Fin K → Bool,
      (rademacherParitySwap j₀ ⁻¹' s).indicator (1 : (Fin K → ℝ) → ℝ≥0∞) (signConfig v) =
        s.indicator 1 (signConfig (boolParityUpdate j₀ v)) := fun v ↦ by
    rw [signConfig_boolParityUpdate]
    by_cases hv : rademacherParitySwap j₀ (signConfig v) ∈ s <;> simp [hv]
  simp_rw [h_pre]
  exact (boolParityUpdate_involutive j₀).bijective.sum_comp
    (fun v ↦ s.indicator (1 : (Fin K → ℝ) → ℝ≥0∞) (signConfig v))

private lemma ae_exists_signConfig (K : ℕ) :
    ∀ᵐ ω ∂rademacherTupleMeasure K, ∃ v : Fin K → Bool, ω = signConfig v := by
  rw [ae_iff, rademacherTupleMeasure_eq_sum]
  have h_meas : MeasurableSet {ω : Fin K → ℝ | ¬ ∃ v : Fin K → Bool, ω = signConfig v} := by
    rw [show {ω : Fin K → ℝ | ¬ ∃ v : Fin K → Bool, ω = signConfig v} =
      (⋃ v : Fin K → Bool, {signConfig v})ᶜ by ext; simp [eq_comm]]
    exact (MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _).compl
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Measure.dirac_apply' _ h_meas, smul_eq_mul, mul_eq_zero, Finset.sum_eq_zero_iff]
  exact Or.inr fun v _ ↦ Set.indicator_of_notMem (by simp) 1

/-- When $1 \le K$, every variable `rademacherParityFamily K i` (`i : Fin (K + 1)`), including the
product parity coordinate `Fin.last K`, has marginal distribution
`TauCeti.Probability.rademacherMeasure` under `ProbabilityTheory.rademacherTupleMeasure`. -/
theorem map_rademacherParityFamily {K : ℕ} (hK : 1 ≤ K) (i : Fin (K + 1)) :
    (rademacherTupleMeasure K).map (rademacherParityFamily K i) =
      TauCeti.Probability.rademacherMeasure := by
  refine Fin.lastCases ?_ ?_ i
  · let j₀ : Fin K := ⟨0, hK⟩
    have hcomp : rademacherParityFamily K (Fin.last K) =
        (fun ω : Fin K → ℝ ↦ ω j₀) ∘ rademacherParitySwap j₀ := by ext; simp [rademacherParitySwap]
    rw [hcomp, ← Measure.map_map (measurable_pi_apply j₀) (measurable_rademacherParitySwap j₀),
      map_rademacherParitySwap j₀, map_eval_rademacherTupleMeasure j₀]
  · intro j; rw [funext (rademacherParityFamily_castSucc j), map_eval_rademacherTupleMeasure j]

/-- When $1 \le K$, each singleton preimage `rademacherParityFamily K i ⁻¹' {x}` has measure `2⁻¹`
for `x ∈ {-1, 1}` and `0` otherwise under `ProbabilityTheory.rademacherTupleMeasure`. -/
theorem rademacherTupleMeasure_rademacherParityFamily_singleton {K : ℕ} (hK : 1 ≤ K)
    (i : Fin (K + 1)) (x : ℝ) :
    rademacherTupleMeasure K (rademacherParityFamily K i ⁻¹' {x}) =
      if x = -1 ∨ x = 1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [← Measure.map_apply (measurable_rademacherParityFamily i) (measurableSet_singleton x),
    map_rademacherParityFamily hK i, TauCeti.Probability.rademacherMeasure_singleton, one_div]

/-- For every $K \in \mathbb{N}$, the $(K + 1)$-variable real family
`ProbabilityTheory.rademacherParityFamily` is $K$-tuplewise independent under
`ProbabilityTheory.rademacherTupleMeasure`. -/
theorem isTuplewiseIndepFun_rademacherParityFamily (K : ℕ) :
    IsTuplewiseIndepFun K (rademacherParityFamily K) (rademacherTupleMeasure K) := by
  intro s hs
  have h_pi := iIndepFun_eval_rademacherTupleMeasure K
  by_cases hlast : Fin.last K ∈ s
  · have h_compl : (sᶜ : Finset (Fin (K + 1))).card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hs]; omega
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h_compl
    have hm_not : m ∉ s := Finset.mem_compl.mp (hm ▸ Finset.mem_singleton_self m)
    obtain ⟨j₀, rfl⟩ := m.eq_castSucc_of_ne_last (fun h_eq ↦ hm_not (h_eq ▸ hlast))
    let idx : s → Fin K := fun i ↦ if hi : i.val = Fin.last K then j₀ else i.val.castPred hi
    have hidx : Function.Injective idx := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab; apply Subtype.ext; simp only at *; dsimp [idx] at hab
      split_ifs at hab with ha_l hb_l hb_l
      · exact ha_l.trans hb_l.symm
      · exact False.elim (hm_not (((congrArg Fin.castSucc hab).trans
          (Fin.castSucc_castPred b hb_l)) ▸ hb))
      · exact False.elim (hm_not (((congrArg Fin.castSucc hab.symm).trans
          (Fin.castSucc_castPred a ha_l)) ▸ ha))
      · rw [← Fin.castSucc_castPred a ha_l, ← Fin.castSucc_castPred b hb_l, hab]
    refine iIndepFun_of_map_eq_self (measurable_rademacherParitySwap j₀)
      (map_rademacherParitySwap j₀) (fun i ↦ measurable_rademacherParityFamily i.val)
      ((h_pi.precomp hidx).congr ?_)
    rintro ⟨i, hi⟩
    filter_upwards [ae_exists_signConfig K] with ω hω
    obtain ⟨v, rfl⟩ := hω
    by_cases hi_l : i = Fin.last K
    · subst hi_l; simp only [idx, ↓reduceDIte, Function.comp_apply, rademacherParityFamily_last]
      exact (prod_rademacherParitySwap_signConfig j₀ v).symm
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi_l
      have hj_ne : j ≠ j₀ := fun h_eq ↦ hm_not (h_eq ▸ hi)
      simp [idx, Fin.castSucc_ne_last, rademacherParitySwap, Function.update_of_ne hj_ne]
  · let idx : s → Fin K := fun i ↦ i.val.castPred (fun h_eq ↦ hlast (h_eq ▸ i.property))
    have hidx : Function.Injective idx := fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ Subtype.ext <| by
      simp only at *
      rw [← Fin.castSucc_castPred a (fun h ↦ hlast (h ▸ ha)),
        ← Fin.castSucc_castPred b (fun h ↦ hlast (h ▸ hb))]
      exact congrArg Fin.castSucc hab
    refine (h_pi.precomp hidx).congr fun ⟨i, hi⟩ ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    simp only [idx]
    conv_rhs =>
      rw [← Fin.castSucc_castPred i (fun h ↦ hlast (h ▸ hi)), rademacherParityFamily_castSucc]

/-- For all `K' ≤ K`, `ProbabilityTheory.rademacherParityFamily` is $K'$-tuplewise independent under
`ProbabilityTheory.rademacherTupleMeasure`. -/
theorem isTuplewiseIndepFun_rademacherParityFamily_of_le {K' K : ℕ} (hK' : K' ≤ K) :
    IsTuplewiseIndepFun K' (rademacherParityFamily K) (rademacherTupleMeasure K) :=
  (isTuplewiseIndepFun_rademacherParityFamily K).mono_of_le_card hK'
    (by rw [Fintype.card_fin]; exact Nat.le_succ K)

/-- Whenever $1 \le K$, the $(K + 1)$-variable real family
`ProbabilityTheory.rademacherParityFamily` is not mutually independent under
`ProbabilityTheory.rademacherTupleMeasure`. -/
theorem not_iIndepFun_rademacherParityFamily {K : ℕ} (hK : 1 ≤ K) :
    ¬ iIndepFun (rademacherParityFamily K) (rademacherTupleMeasure K) := by
  intro h_ind
  have : NeZero K := ⟨(Nat.pos_of_ne_zero (by omega)).ne'⟩
  let target : Fin (K + 1) → ℝ := Fin.lastCases 1 (fun j ↦ if j = 0 then -1 else 1)
  have h_eq := h_ind.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i ↦ {target i}) (fun _ _ ↦ measurableSet_singleton _)
  have h_empty : (⋂ i ∈ (Finset.univ : Finset (Fin (K + 1))),
      rademacherParityFamily K i ⁻¹' {target i}) = ∅ := by
    ext ω; simp only [Set.mem_iInter, Finset.mem_univ, forall_const, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hω
    have h_last : ∏ j : Fin K, ω j = 1 := by
      simpa [target, rademacherParityFamily_last] using hω (Fin.last K)
    have h_coord : ∀ j : Fin K, ω j = if j = 0 then -1 else 1 := fun j ↦ by
      simpa [target, rademacherParityFamily_castSucc] using hω j.castSucc
    have h_prod : ∏ j : Fin K, ω j = -1 := by
      simp_rw [h_coord]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin K)),
        Finset.prod_eq_one fun j hj ↦ ite_eq_right_iff.mpr fun h0 ↦
          False.elim (Finset.ne_of_mem_erase hj h0)]
      simp
    linarith
  rw [h_empty, measure_empty] at h_eq
  have h_atom : ∀ i : Fin (K + 1), target i = -1 ∨ target i = 1 := by
    refine Fin.lastCases (by simp [target]) fun j ↦ ?_
    dsimp only [target]; rw [Fin.lastCases_castSucc]; by_cases hj : j = 0 <;> simp [hj]
  have h_prod : ∏ i ∈ (Finset.univ : Finset (Fin (K + 1))),
      rademacherTupleMeasure K (rademacherParityFamily K i ⁻¹' {target i}) =
        ((2 : ℝ≥0∞)⁻¹) ^ (K + 1) := by
    rw [Finset.prod_congr rfl fun i _ ↦
      (rademacherTupleMeasure_rademacherParityFamily_singleton hK i (target i)).trans
        (ite_eq_left_iff.mpr fun hnot ↦ absurd (h_atom i) hnot)]
    simp
  rw [h_prod] at h_eq
  exact pow_ne_zero (K + 1) (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h_eq.symm

/-- Whenever $1 \le K$, the $(K + 1)$-variable real family
`ProbabilityTheory.rademacherParityFamily` is not $(K + 1)$-tuplewise independent under
`ProbabilityTheory.rademacherTupleMeasure`. -/
theorem not_isTuplewiseIndepFun_succ_rademacherParityFamily {K : ℕ} (hK : 1 ≤ K) :
    ¬ IsTuplewiseIndepFun (K + 1) (rademacherParityFamily K) (rademacherTupleMeasure K) :=
  fun h ↦ not_iIndepFun_rademacherParityFamily hK
    (IsTuplewiseIndepFun.iIndepFun_of_card (by simpa using h))

/-- Concrete Rademacher parity separation at every order $K \ge 1$: the carrier `Fin K → ℝ` is
nontrivial, and `ProbabilityTheory.rademacherParityFamily` is $K$-tuplewise independent yet neither
$(K + 1)$-tuplewise independent nor mutually independent under
`ProbabilityTheory.rademacherTupleMeasure`. -/
theorem rademacherParityFamily_separation {K : ℕ} (hK : 1 ≤ K) :
    Nontrivial (Fin K → ℝ) ∧
      IsTuplewiseIndepFun K (rademacherParityFamily K) (rademacherTupleMeasure K) ∧
      ¬ IsTuplewiseIndepFun (K + 1) (rademacherParityFamily K) (rademacherTupleMeasure K) ∧
      ¬ iIndepFun (rademacherParityFamily K) (rademacherTupleMeasure K) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact ⟨inferInstance, isTuplewiseIndepFun_rademacherParityFamily K,
    not_isTuplewiseIndepFun_succ_rademacherParityFamily hK,
    not_iIndepFun_rademacherParityFamily hK⟩

/-- Strictness of the $K$-tuplewise independence hierarchy at every order $K \ge 1$: there exist a
nontrivial probability space `(Ω, μ)` and a $(K + 1)$-variable real-valued family
`X : Fin (K + 1) → Ω → ℝ` that is $K$-tuplewise independent under `μ`, yet neither
$(K + 1)$-tuplewise independent nor mutually independent under `μ`. -/
theorem exists_isTuplewiseIndepFun_not_succ {K : ℕ} (hK : 1 ≤ K) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (X : Fin (K + 1) → Ω → ℝ),
      IsTuplewiseIndepFun K X μ ∧ ¬ IsTuplewiseIndepFun (K + 1) X μ ∧ ¬ iIndepFun X μ := by
  obtain ⟨hnt, hK_ind, hnot_succ, hnot_mut⟩ := rademacherParityFamily_separation hK
  exact ⟨Fin K → ℝ, inferInstance, hnt, rademacherTupleMeasure K, inferInstance,
    rademacherParityFamily K, hK_ind, hnot_succ, hnot_mut⟩

end RademacherParity

end ProbabilityTheory

end
