module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Free Ultrafilters and Bounded Family Ultralimits

This module develops free (non-principal) ultrafilters on general types, topological convergence of
bounded families in proper metric spaces along ultrafilters, and the bundled contractive continuous
linear and unital `⋆`-algebra ultralimit operators on `ℓ^∞(ι, E)` and `ℓ^∞(ι, A)`.

## Main declarations

* `Ultrafilter.IsFree`, `Ultrafilter.isFree_iff`, `Ultrafilter.exists_isFree_sets_eq_iff`,
  `Ultrafilter.exists_isFree_iff_infinite`, `Ultrafilter.isFree_hyperfilter`,
  `Ultrafilter.not_isFree_pure`, `Ultrafilter.exists_nontrivial_isFree`,
  `Ultrafilter.exists_nontrivial_not_isFree`: free ultrafilters characterized by refinement of
  `Filter.cofinite` and by set-theoretic axioms, with `Filter.hyperfilter`, principal `pure`, and
  `Nontrivial` positive and negative witnesses.
* `Bornology.IsBounded.existsUnique_tendsto_ultrafilter`,
  `Bornology.IsBounded.tendsto_limUnder_ultrafilter`, `Ultrafilter.norm_limUnder_le`: unique
  topological convergence of bounded families in proper metric spaces along an ultrafilter and
  eventual norm bounds.
* `lp.ultralimitCLM`, `lp.ultralimitStarAlgHom`: the bundled contractive continuous linear map
  `lp (fun _ : ι ↦ E) ⊤ →L[𝕜] E` (of operator norm `1` when `E` is nontrivial) and unital
  `⋆`-algebra homomorphism `lp (fun _ : ι ↦ A) ⊤ →⋆ₐ[𝕜] A`, together with order monotonicity and
  positivity on `lp (fun _ : ι ↦ ℝ) ⊤`.

## References

* Emanuele Bottazzi, Mikhail G. Katz, *Infinitesimals via Cauchy sequences: Refining the
  classical equivalence*, arXiv:2106.00229 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section FreeUltrafilters

namespace Ultrafilter

variable {α : Type*}

/-- An ultrafilter `U` on a type `α` is *free* (or *non-principal*) if its underlying filter
refines the cofinite filter `Filter.cofinite`. -/
def IsFree (U : Ultrafilter α) : Prop :=
  (U : Filter α) ≤ Filter.cofinite

/-- Definitional equality characterizing `Ultrafilter.IsFree` as refinement of `Filter.cofinite`.
-/
theorem isFree_def (U : Ultrafilter α) :
    U.IsFree = ((U : Filter α) ≤ Filter.cofinite) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.IsFree` as `(U : Filter α) ≤ Filter.cofinite`. -/
@[simp, grind =]
theorem isFree_iff (U : Ultrafilter α) :
    U.IsFree ↔ (U : Filter α) ≤ Filter.cofinite :=
  Iff.rfl

/-- An ultrafilter `U` on `α` is free if and only if the complement of every finite subset of `α`
belongs to `U`. -/
theorem isFree_iff_compl_mem_of_finite (U : Ultrafilter α) :
    U.IsFree ↔ ∀ s : Set α, s.Finite → sᶜ ∈ U := by
  rw [isFree_iff, Filter.le_def]
  refine ⟨fun h s hs ↦ h sᶜ (by simpa using hs), fun h s hs ↦ ?_⟩
  simpa using h sᶜ (Filter.mem_cofinite.mp hs)

/-- An ultrafilter `U` on `α` is free if and only if no finite subset of `α` belongs to `U`. -/
theorem isFree_iff_notMem_of_finite (U : Ultrafilter α) :
    U.IsFree ↔ ∀ s : Set α, s.Finite → s ∉ U := by
  rw [isFree_iff_compl_mem_of_finite]
  exact forall₂_congr fun s _ ↦ U.compl_mem_iff_notMem

/-- Set-theoretic characterization of the member families of free ultrafilters on `α`: a family
`𝒮 ⊆ Set α` is the underlying set family of a free ultrafilter if and only if `∅ ∉ 𝒮`, `𝒮` is
closed under binary intersections and supersets, every subset or its complement lies in `𝒮`, and
no finite subset lies in `𝒮`. -/
theorem exists_isFree_sets_eq_iff (𝒮 : Set (Set α)) :
    (∃ U : Ultrafilter α, U.IsFree ∧ (U : Filter α).sets = 𝒮) ↔
      ∅ ∉ 𝒮 ∧
        (∀ A B : Set α, A ∈ 𝒮 → B ∈ 𝒮 → A ∩ B ∈ 𝒮) ∧
        (∀ A B : Set α, A ∈ 𝒮 → A ⊆ B → B ∈ 𝒮) ∧
        (∀ A : Set α, A ∈ 𝒮 ∨ Aᶜ ∈ 𝒮) ∧
        ∀ F : Set α, F.Finite → F ∉ 𝒮 := by
  refine ⟨?_, fun ⟨hempty, hinter, hmono, hultra, hfin⟩ ↦ ?_⟩
  · rintro ⟨U, hU, rfl⟩
    have hempty : ∅ ∉ (U : Filter α) := fun h ↦ U.neBot.ne (Filter.empty_mem_iff_bot.mp h)
    exact ⟨hempty, fun _ _ ↦ Filter.inter_mem, fun _ _ ↦ Filter.mem_of_superset,
      U.mem_or_compl_mem, (isFree_iff_notMem_of_finite U).mp hU⟩
  · have huniv : Set.univ ∈ 𝒮 :=
      (hultra Set.univ).resolve_right fun h ↦ hempty (Set.compl_univ ▸ h)
    let f : Filter α :=
      { sets := 𝒮
        univ_sets := huniv
        sets_of_superset := fun hA hAB ↦ hmono _ _ hA hAB
        inter_sets := fun hA hB ↦ hinter _ _ hA hB }
    have hcompl : ∀ s : Set α, sᶜ ∉ f ↔ s ∈ f := fun s ↦
      ⟨fun hsc ↦ (hultra s).resolve_right hsc,
       fun hs hsc ↦ hempty (Set.inter_compl_self s ▸ hinter s sᶜ hs hsc)⟩
    refine ⟨Ultrafilter.ofComplNotMemIff f hcompl, ?_, rfl⟩
    exact (isFree_iff_notMem_of_finite _).mpr hfin

variable (α) in
/-- On any infinite type `α`, Mathlib's `Filter.hyperfilter α` is a free ultrafilter. -/
theorem isFree_hyperfilter [Infinite α] : (Filter.hyperfilter α).IsFree :=
  Filter.hyperfilter_le_cofinite

/-- Any type admitting a free ultrafilter is infinite. -/
theorem IsFree.infinite {U : Ultrafilter α} (hU : U.IsFree) : Infinite α := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact (isFree_iff_notMem_of_finite U).mp hU Set.univ Set.finite_univ Filter.univ_mem

variable (α) in
/-- A type `α` admits a free ultrafilter if and only if `α` is infinite. -/
theorem exists_isFree_iff_infinite : (∃ U : Ultrafilter α, U.IsFree) ↔ Infinite α :=
  ⟨fun ⟨_, hU⟩ ↦ hU.infinite, fun _ ↦ ⟨Filter.hyperfilter α, isFree_hyperfilter α⟩⟩

/-- No principal ultrafilter `pure a` on `α` is free. -/
theorem not_isFree_pure (a : α) : ¬ (pure a : Ultrafilter α).IsFree := by
  rw [isFree_iff_notMem_of_finite]
  intro h
  exact h {a} (Set.finite_singleton a) rfl

/-- Nontrivial positive witness for `Ultrafilter.IsFree`: there exist a nontrivial carrier `α` and
an ultrafilter `U : Ultrafilter α` such that `U.IsFree`. -/
theorem exists_nontrivial_isFree :
    ∃ (α : Type) (U : Ultrafilter α), Nontrivial α ∧ U.IsFree :=
  ⟨ℕ, Filter.hyperfilter ℕ, inferInstance, isFree_hyperfilter ℕ⟩

/-- Nontrivial negative witness for `Ultrafilter.IsFree`: there exist a nontrivial carrier `α` and
an ultrafilter `U : Ultrafilter α` such that `¬ U.IsFree`. -/
theorem exists_nontrivial_not_isFree :
    ∃ (α : Type) (U : Ultrafilter α), Nontrivial α ∧ ¬ U.IsFree :=
  ⟨ℕ, pure 0, inferInstance, not_isFree_pure 0⟩

/-- An ultrafilter on `ℕ` is free if and only if it refines `Filter.atTop`. -/
theorem isFree_nat_iff (U : Ultrafilter ℕ) :
    U.IsFree ↔ (U : Filter ℕ) ≤ Filter.atTop := by
  rw [isFree_iff, Nat.cofinite_eq_atTop]

/-- Every free ultrafilter on `ℕ` refines `Filter.atTop`. -/
theorem IsFree.le_atTop {U : Ultrafilter ℕ} (hU : U.IsFree) :
    (U : Filter ℕ) ≤ Filter.atTop :=
  (isFree_nat_iff U).mp hU

/-- If two maps into a nonempty topological space agree on a member set of an ultrafilter `U`,
their topological limits `Filter.limUnder` along `U` coincide. -/
theorem limUnder_congr_sets {X : Type*} [TopologicalSpace X] [Nonempty X] {U : Ultrafilter α}
    {f g : α → X} (hfg : {a : α | f a = g a} ∈ (U : Filter α)) :
    (U : Filter α).limUnder f = (U : Filter α).limUnder g :=
  congr_arg Filter.lim (Filter.map_congr hfg)

/-- Along a free ultrafilter, altering a map into a nonempty topological space on a finite set
leaves `Filter.limUnder` unchanged. -/
theorem IsFree.limUnder_congr_cofinite {X : Type*} [TopologicalSpace X] [Nonempty X]
    {U : Ultrafilter α} (hU : U.IsFree) {f g : α → X} (hfin : {a : α | f a ≠ g a}.Finite) :
    (U : Filter α).limUnder f = (U : Filter α).limUnder g :=
  limUnder_congr_sets <|
    Filter.mem_of_superset ((isFree_iff_compl_mem_of_finite U).mp hU _ hfin) fun _ ↦ not_not.mp

/-- Along a free ultrafilter on `α`, if `f` converges along `Filter.cofinite` to `x` in a nonempty
Hausdorff space, then `(U : Filter α).limUnder f = x`. -/
theorem IsFree.limUnder_eq_of_tendsto_cofinite {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nonempty X] {U : Ultrafilter α} (hU : U.IsFree) {f : α → X} {x : X}
    (hf : Filter.Tendsto f Filter.cofinite (nhds x)) :
    (U : Filter α).limUnder f = x :=
  (hf.mono_left hU).limUnder_eq

/-- Along a free ultrafilter on `ℕ`, if a sequence `f` converges along `Filter.atTop` to `x` in a
nonempty Hausdorff space, then `(U : Filter ℕ).limUnder f = x`. -/
theorem IsFree.limUnder_eq_of_tendsto_atTop {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nonempty X] {U : Ultrafilter ℕ} (hU : U.IsFree) {f : ℕ → X} {x : X}
    (hf : Filter.Tendsto f Filter.atTop (nhds x)) :
    (U : Filter ℕ).limUnder f = x :=
  (hf.mono_left hU.le_atTop).limUnder_eq

/-- Along a free ultrafilter on `ℕ`, if `r` diverges to `Filter.atTop` in a preorder, every upper
ray `{n : ℕ | R ≤ r n}` belongs to `U`. -/
theorem IsFree.eventually_ge_of_tendsto_atTop {β : Type*} [Preorder β] {U : Ultrafilter ℕ}
    (hU : U.IsFree) {r : ℕ → β} (hr : Filter.Tendsto r Filter.atTop Filter.atTop) (R : β) :
    ∀ᶠ n in (U : Filter ℕ), R ≤ r n :=
  hU.le_atTop (Filter.tendsto_atTop.mp hr R)

end Ultrafilter

end FreeUltrafilters

section ProperMetricUltralimits

open scoped ENNReal

/-- Every bounded family `f : ι → X` into a proper metric space converges along any ultrafilter `U`
on `ι` to a unique limit in `X`. -/
theorem Bornology.IsBounded.existsUnique_tendsto_ultrafilter {ι X : Type*} [MetricSpace X]
    [ProperSpace X] {f : ι → X} (hf : Bornology.IsBounded (Set.range f)) (U : Ultrafilter ι) :
    ∃! x : X, Filter.Tendsto f (U : Filter ι) (nhds x) := by
  obtain ⟨i₀⟩ : Nonempty ι := Filter.nonempty_of_neBot (f := (U : Filter ι))
  obtain ⟨r, hr⟩ := hf.subset_closedBall (f i₀)
  have hmem : Metric.closedBall (f i₀) r ∈ U.map f :=
    Filter.mem_map.mpr (Filter.Eventually.of_forall fun i ↦ hr ⟨i, rfl⟩)
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (f i₀) r).ultrafilter_le_nhds' (U.map f) hmem
  exact ⟨x, hx, fun y hy ↦ tendsto_nhds_unique hy hx⟩

/-- Every bounded family `f : ι → X` into a nonempty proper metric space converges along any
ultrafilter `U` on `ι` to `(U : Filter ι).limUnder f`. -/
theorem Bornology.IsBounded.tendsto_limUnder_ultrafilter {ι X : Type*} [MetricSpace X]
    [ProperSpace X] [Nonempty X] {f : ι → X} (hf : Bornology.IsBounded (Set.range f))
    (U : Ultrafilter ι) :
    Filter.Tendsto f (U : Filter ι) (nhds ((U : Filter ι).limUnder f)) := by
  obtain ⟨x, hx, _⟩ := hf.existsUnique_tendsto_ultrafilter U
  rwa [hx.limUnder_eq]

/-- For a bounded family `f : ι → X` into a nonempty proper metric space, every closed `ε`-ball
around `(U : Filter ι).limUnder f` contains `f i` eventually along `U`. -/
theorem Bornology.IsBounded.eventually_dist_limUnder_le {ι X : Type*} [MetricSpace X]
    [ProperSpace X] [Nonempty X] {f : ι → X} (hf : Bornology.IsBounded (Set.range f))
    (U : Ultrafilter ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (U : Filter ι), dist (f i) ((U : Filter ι).limUnder f) ≤ ε :=
  (hf.tendsto_limUnder_ultrafilter U) (Metric.closedBall_mem_nhds _ hε)

/-- If every closed `ε`-ball around `x` in a nonempty metric space contains `f i` eventually along
an ultrafilter `U`, then `(U : Filter ι).limUnder f = x`. -/
theorem Ultrafilter.limUnder_eq_of_forall_dist_le {ι X : Type*} [MetricSpace X] [Nonempty X]
    {U : Ultrafilter ι} {f : ι → X} {x : X}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι), dist (f i) x ≤ ε) :
    (U : Filter ι).limUnder f = x := by
  refine (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_).limUnder_eq
  filter_upwards [h (ε / 2) (half_pos hε)] with i hi
  linarith

/-- Metric `ε`-ball uniqueness characterization of the ultralimit of a bounded family in a proper
metric space. -/
theorem Bornology.IsBounded.existsUnique_eventually_dist_le {ι X : Type*} [MetricSpace X]
    [ProperSpace X] {f : ι → X} (hf : Bornology.IsBounded (Set.range f)) (U : Ultrafilter ι) :
    ∃! x : X, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι), dist (f i) x ≤ ε := by
  obtain ⟨i₀⟩ : Nonempty ι := Filter.nonempty_of_neBot (f := (U : Filter ι))
  have : Nonempty X := ⟨f i₀⟩
  exact ⟨(U : Filter ι).limUnder f, fun _ hε ↦ hf.eventually_dist_limUnder_le U hε,
    fun _ hx ↦ (Ultrafilter.limUnder_eq_of_forall_dist_le hx).symm⟩

/-- A family `f : ι → E` into a normed additive commutative group belongs to `ℓ^∞(ι, E)`
(`Memℓp f ⊤`) if and only if its range is metrically bounded. -/
theorem memℓp_infty_iff_isBounded_range {ι E : Type*} [NormedAddCommGroup E] (f : ι → E) :
    Memℓp f ⊤ ↔ Bornology.IsBounded (Set.range f) := by
  rw [memℓp_infty_iff, isBounded_iff_forall_norm_le]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact hM ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hM (f i) ⟨i, rfl⟩

/-- Any sequence into a seminormed additive commutative group that is norm-bounded on a tail
`n ≥ N` has bounded range on all of `ℕ`. -/
theorem Bornology.isBounded_range_of_forall_norm_le_of_ge {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} {N : ℕ} {M : ℝ} (hM : ∀ n : ℕ, N ≤ n → ‖f n‖ ≤ M) :
    Bornology.IsBounded (Set.range f) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max M (∑ k ∈ Finset.range N, ‖f k‖), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · exact (hM n hn).trans (le_max_left _ _)
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
    exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (f k)) hmem).trans (le_max_right _ _)

/-- In a proper normed additive commutative group `E`, if `‖f i‖ ≤ M` eventually along an
ultrafilter `U`, then `‖(U : Filter ι).limUnder f‖ ≤ M`. -/
theorem Ultrafilter.norm_limUnder_le {ι E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (U : Ultrafilter ι) {f : ι → E} {M : ℝ} (hM : ∀ᶠ i in (U : Filter ι), ‖f i‖ ≤ M) :
    ‖(U : Filter ι).limUnder f‖ ≤ M := by
  have hmem : Metric.closedBall (0 : E) M ∈ U.map f := by
    refine Filter.mem_map.mpr ?_
    filter_upwards [hM] with i hi
    simpa [Metric.mem_closedBall] using hi
  obtain ⟨x, hx_mem, hx_le⟩ :=
    (isCompact_closedBall (0 : E) M).ultrafilter_le_nhds' (U.map f) hmem
  have hx_tendsto : Filter.Tendsto f (U : Filter ι) (nhds x) := hx_le
  rw [hx_tendsto.limUnder_eq]
  simpa [Metric.mem_closedBall] using hx_mem

/-- In a proper normed additive commutative group `E`, if `‖f i‖ ≤ M` for all `i : ι`, then
`‖(U : Filter ι).limUnder f‖ ≤ M`. -/
theorem Ultrafilter.norm_limUnder_le_of_forall {ι E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (U : Ultrafilter ι) {f : ι → E} {M : ℝ} (hM : ∀ i : ι, ‖f i‖ ≤ M) :
    ‖(U : Filter ι).limUnder f‖ ≤ M :=
  Ultrafilter.norm_limUnder_le U (Filter.Eventually.of_forall hM)

/-- Positive witness for metric range boundedness on `ℝ`: the alternating sequence `n ↦ (-1)^n`
has bounded range. -/
theorem Bornology.isBounded_range_neg_one_pow :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ (-1 : ℝ) ^ n) := by
  rw [isBounded_iff_forall_norm_le]
  exact ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩

/-- Negative witness for metric range boundedness on `ℝ`: the natural-number cast sequence
`n ↦ (n : ℝ)` does not have bounded range. -/
theorem Bornology.not_isBounded_range_natCast :
    ¬ Bornology.IsBounded (Set.range fun n : ℕ ↦ (n : ℝ)) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle := hM (n : ℝ) ⟨n, rfl⟩
  rw [Real.norm_natCast] at hle
  linarith

end ProperMetricUltralimits

section LpUltralimitOperators

open scoped ENNReal

namespace lp

/-- Every element `x ∈ lp (fun _ : ι ↦ E) ⊤` has metrically bounded range in `E`. -/
theorem isBounded_range {ι E : Type*} [NormedAddCommGroup E] (x : lp (fun _ : ι ↦ E) ⊤) :
    Bornology.IsBounded (Set.range x) :=
  (memℓp_infty_iff_isBounded_range x).mp x.memℓp

/-- Every element `x ∈ lp (fun _ : ι ↦ E) ⊤` in a proper normed additive commutative group `E`
converges along an ultrafilter `U` to `(U : Filter ι).limUnder x`. -/
theorem tendsto_limUnder_ultrafilter {ι E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (U : Ultrafilter ι) (x : lp (fun _ : ι ↦ E) ⊤) :
    Filter.Tendsto x (U : Filter ι) (nhds ((U : Filter ι).limUnder x)) :=
  (lp.isBounded_range x).tendsto_limUnder_ultrafilter U

/-- For `x ∈ lp (fun _ : ι ↦ E) ⊤` in a proper normed additive commutative group `E`, the
ultralimit of the coordinate norms equals the norm of the ultralimit. -/
theorem limUnder_norm {ι E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (U : Ultrafilter ι) (x : lp (fun _ : ι ↦ E) ⊤) :
    (U : Filter ι).limUnder (fun i ↦ ‖x i‖) = ‖(U : Filter ι).limUnder x‖ :=
  ((continuous_norm.tendsto _).comp (lp.tendsto_limUnder_ultrafilter U x)).limUnder_eq

/-- The contractive continuous `𝕜`-linear ultralimit operator `lp (fun _ : ι ↦ E) ⊤ →L[𝕜] E`
sending `x` to `(U : Filter ι).limUnder x` in a proper normed space `E`. -/
noncomputable def ultralimitCLM (𝕜 : Type*) [NormedField 𝕜] {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] (U : Ultrafilter ι) :
    lp (fun _ : ι ↦ E) ⊤ →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (U : Filter ι).limUnder x
      map_add' := fun x y ↦
        ((lp.tendsto_limUnder_ultrafilter U x).add
          (lp.tendsto_limUnder_ultrafilter U y)).limUnder_eq
      map_smul' := fun c x ↦ by
        rw [FunLike.coe_smul, Pi.smul_def, RingHom.id_apply]
        exact ((lp.tendsto_limUnder_ultrafilter U x).const_smul c).limUnder_eq }
    1
    (fun x ↦ by
      rw [one_mul]
      exact Ultrafilter.norm_limUnder_le_of_forall U fun i ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero x i)

/-- Function-level unfolding of `lp.ultralimitCLM` via `Filter.limUnder`. -/
theorem ultralimitCLM_def (𝕜 : Type*) [NormedField 𝕜] {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] (U : Ultrafilter ι) :
    ⇑(lp.ultralimitCLM 𝕜 (E := E) U) = fun x : lp (fun _ : ι ↦ E) ⊤ ↦ (U : Filter ι).limUnder x :=
  rfl

/-- Evaluating `lp.ultralimitCLM` at `x` returns `(U : Filter ι).limUnder x`. -/
@[simp, grind =]
theorem ultralimitCLM_apply (𝕜 : Type*) [NormedField 𝕜] {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] (U : Ultrafilter ι)
    (x : lp (fun _ : ι ↦ E) ⊤) :
    lp.ultralimitCLM 𝕜 U x = (U : Filter ι).limUnder x :=
  rfl

/-- Every `x ∈ lp (fun _ : ι ↦ E) ⊤` converges along `U` to `lp.ultralimitCLM 𝕜 U x`. -/
theorem tendsto_ultralimitCLM (𝕜 : Type*) [NormedField 𝕜] {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] (U : Ultrafilter ι)
    (x : lp (fun _ : ι ↦ E) ⊤) :
    Filter.Tendsto x (U : Filter ι) (nhds (lp.ultralimitCLM 𝕜 U x)) := by
  rw [ultralimitCLM_apply]
  exact lp.tendsto_limUnder_ultrafilter U x

/-- `lp.ultralimitCLM` evaluates any constant family `x i = v` to `v`. -/
theorem ultralimitCLM_of_forall_eq (𝕜 : Type*) [NormedField 𝕜] {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] (U : Ultrafilter ι)
    {x : lp (fun _ : ι ↦ E) ⊤} {v : E} (hx : ∀ i : ι, x i = v) :
    lp.ultralimitCLM 𝕜 U x = v := by
  have hfn : (x : ι → E) = Function.const ι v := funext hx
  rw [ultralimitCLM_apply, hfn]
  exact tendsto_const_nhds.limUnder_eq

/-- The operator norm of `lp.ultralimitCLM` is at most `1`. -/
theorem norm_ultralimitCLM_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] (U : Ultrafilter ι) :
    ‖lp.ultralimitCLM 𝕜 (E := E) U‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- On any nontrivial proper normed space `E`, `lp.ultralimitCLM` has operator norm equal to `1`.
-/
@[simp]
theorem norm_ultralimitCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] [Nontrivial E] (U : Ultrafilter ι) :
    ‖lp.ultralimitCLM 𝕜 (E := E) U‖ = 1 := by
  refine le_antisymm (norm_ultralimitCLM_le 𝕜 U) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : lp (fun _ : ι ↦ E) ⊤ :=
    ⟨Function.const ι v, memℓp_infty ⟨‖v‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  have hx_norm : ‖x‖ ≤ ‖v‖ :=
    lp.norm_le_of_forall_le hv_pos.le fun _ ↦ le_rfl
  have hx_eval : lp.ultralimitCLM 𝕜 U x = v :=
    ultralimitCLM_of_forall_eq 𝕜 U fun _ ↦ rfl
  have hle : ‖v‖ ≤ ‖lp.ultralimitCLM 𝕜 (E := E) U‖ * ‖v‖ :=
    calc
      ‖v‖ = ‖lp.ultralimitCLM 𝕜 U x‖ := by rw [hx_eval]
      _ ≤ ‖lp.ultralimitCLM 𝕜 (E := E) U‖ * ‖x‖ := (lp.ultralimitCLM 𝕜 U).le_opNorm x
      _ ≤ ‖lp.ultralimitCLM 𝕜 (E := E) U‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
  exact (le_mul_iff_one_le_left hv_pos).mp hle

/-- The unital `⋆`-algebra ultralimit homomorphism `lp (fun _ : ι ↦ A) ⊤ →⋆ₐ[𝕜] A` into a proper
normed unital `⋆`-algebra `A` (`NormOneClass A`, `NormedStarGroup A`) over `𝕜` along an
ultrafilter `U`. -/
noncomputable def ultralimitStarAlgHom (𝕜 : Type*) [NormedField 𝕜] {ι A : Type*}
    [NormedRing A] [NormOneClass A] [StarRing A] [NormedStarGroup A]
    [NormedAlgebra 𝕜 A] [ProperSpace A] (U : Ultrafilter ι) :
    lp (fun _ : ι ↦ A) ⊤ →⋆ₐ[𝕜] A where
  toFun x := (U : Filter ι).limUnder x
  map_one' := tendsto_const_nhds.limUnder_eq
  map_mul' x y :=
    ((lp.tendsto_limUnder_ultrafilter U x).mul
      (lp.tendsto_limUnder_ultrafilter U y)).limUnder_eq
  map_zero' := tendsto_const_nhds.limUnder_eq
  map_add' x y :=
    ((lp.tendsto_limUnder_ultrafilter U x).add
      (lp.tendsto_limUnder_ultrafilter U y)).limUnder_eq
  commutes' c := by
    have hconst : (algebraMap 𝕜 (lp (fun _ : ι ↦ A) ⊤) c : ι → A) =
        Function.const ι (algebraMap 𝕜 A c) := by
      ext i
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hconst]
    exact tendsto_const_nhds.limUnder_eq
  map_star' x :=
    ((continuous_star.tendsto _).comp
      (lp.tendsto_limUnder_ultrafilter U x)).limUnder_eq

/-- Function-level unfolding of `lp.ultralimitStarAlgHom` via `Filter.limUnder`. -/
theorem ultralimitStarAlgHom_def (𝕜 : Type*) [NormedField 𝕜] {ι A : Type*}
    [NormedRing A] [NormOneClass A] [StarRing A] [NormedStarGroup A]
    [NormedAlgebra 𝕜 A] [ProperSpace A] (U : Ultrafilter ι) :
    ⇑(lp.ultralimitStarAlgHom 𝕜 (ι := ι) (A := A) U) =
      fun x : lp (fun _ : ι ↦ A) ⊤ ↦ (U : Filter ι).limUnder x :=
  rfl

/-- Evaluating `lp.ultralimitStarAlgHom` at `x` returns `(U : Filter ι).limUnder x`. -/
@[simp, grind =]
theorem ultralimitStarAlgHom_apply (𝕜 : Type*) [NormedField 𝕜] {ι A : Type*}
    [NormedRing A] [NormOneClass A] [StarRing A] [NormedStarGroup A]
    [NormedAlgebra 𝕜 A] [ProperSpace A] (U : Ultrafilter ι)
    (x : lp (fun _ : ι ↦ A) ⊤) :
    lp.ultralimitStarAlgHom 𝕜 U x = (U : Filter ι).limUnder x :=
  rfl

/-- `lp.ultralimitStarAlgHom` and `lp.ultralimitCLM` have the exact same underlying map. -/
theorem coe_ultralimitStarAlgHom (𝕜 : Type*) [NormedField 𝕜] {ι A : Type*}
    [NormedRing A] [NormOneClass A] [StarRing A] [NormedStarGroup A]
    [NormedAlgebra 𝕜 A] [ProperSpace A] (U : Ultrafilter ι) :
    ⇑(lp.ultralimitStarAlgHom 𝕜 (ι := ι) (A := A) U) = ⇑(lp.ultralimitCLM 𝕜 (E := A) U) :=
  rfl

/-- Contractivity of `lp.ultralimitStarAlgHom`: `‖lp.ultralimitStarAlgHom 𝕜 U x‖ ≤ ‖x‖`. -/
theorem norm_ultralimitStarAlgHom_le (𝕜 : Type*) [NormedField 𝕜] {ι A : Type*}
    [NormedRing A] [NormOneClass A] [StarRing A] [NormedStarGroup A]
    [NormedAlgebra 𝕜 A] [ProperSpace A] (U : Ultrafilter ι)
    (x : lp (fun _ : ι ↦ A) ⊤) :
    ‖lp.ultralimitStarAlgHom 𝕜 U x‖ ≤ ‖x‖ :=
  Ultrafilter.norm_limUnder_le_of_forall U fun i ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero x i

end lp

end LpUltralimitOperators

section RealOrderUltralimits

open scoped ENNReal

/-- Eventual monotonicity of `Filter.limUnder` along an ultrafilter on bounded real families. -/
theorem Ultrafilter.limUnder_le_of_eventually_le {ι : Type*} (U : Ultrafilter ι) {x y : ι → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) (hy : Bornology.IsBounded (Set.range y))
    (hxy : ∀ᶠ i in (U : Filter ι), x i ≤ y i) :
    (U : Filter ι).limUnder x ≤ (U : Filter ι).limUnder y :=
  le_of_tendsto_of_tendsto (hx.tendsto_limUnder_ultrafilter U)
    (hy.tendsto_limUnder_ultrafilter U) hxy

/-- Pointwise monotonicity of `Filter.limUnder` along an ultrafilter on bounded real families. -/
theorem Ultrafilter.limUnder_mono {ι : Type*} (U : Ultrafilter ι) {x y : ι → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) (hy : Bornology.IsBounded (Set.range y))
    (hxy : ∀ i : ι, x i ≤ y i) :
    (U : Filter ι).limUnder x ≤ (U : Filter ι).limUnder y :=
  Ultrafilter.limUnder_le_of_eventually_le U hx hy (Filter.Eventually.of_forall hxy)

/-- Cofinite monotonicity of `Filter.limUnder` along a free ultrafilter on bounded real families. -/
theorem Ultrafilter.IsFree.limUnder_le_of_cofinite_le {ι : Type*} {U : Ultrafilter ι}
    (hU : U.IsFree) {x y : ι → ℝ} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y)) (hfin : {i : ι | ¬ x i ≤ y i}.Finite) :
    (U : Filter ι).limUnder x ≤ (U : Filter ι).limUnder y :=
  Ultrafilter.limUnder_le_of_eventually_le U hx hy
    (Filter.mem_of_superset
      ((Ultrafilter.isFree_iff_compl_mem_of_finite U).mp hU _ hfin) fun _ ↦ not_not.mp)

/-- Eventual coordinatewise monotonicity of `lp.ultralimitCLM` on `lp (fun _ : ι ↦ ℝ) ⊤`. -/
theorem lp.ultralimitCLM_le_of_eventually_le {ι : Type*} (U : Ultrafilter ι)
    {x y : lp (fun _ : ι ↦ ℝ) ⊤} (hxy : ∀ᶠ i in (U : Filter ι), x i ≤ y i) :
    lp.ultralimitCLM ℝ U x ≤ lp.ultralimitCLM ℝ U y := by
  rw [lp.ultralimitCLM_apply, lp.ultralimitCLM_apply]
  exact Ultrafilter.limUnder_le_of_eventually_le U (lp.isBounded_range x) (lp.isBounded_range y) hxy

/-- Coordinatewise monotonicity of `lp.ultralimitCLM` on `lp (fun _ : ι ↦ ℝ) ⊤`. -/
theorem lp.ultralimitCLM_mono {ι : Type*} (U : Ultrafilter ι)
    {x y : lp (fun _ : ι ↦ ℝ) ⊤} (hxy : ∀ i : ι, x i ≤ y i) :
    lp.ultralimitCLM ℝ U x ≤ lp.ultralimitCLM ℝ U y :=
  lp.ultralimitCLM_le_of_eventually_le U (Filter.Eventually.of_forall hxy)

/-- Eventual positivity of `lp.ultralimitCLM` on `lp (fun _ : ι ↦ ℝ) ⊤`. -/
theorem lp.ultralimitCLM_nonneg_of_eventually {ι : Type*} (U : Ultrafilter ι)
    {x : lp (fun _ : ι ↦ ℝ) ⊤} (hx : ∀ᶠ i in (U : Filter ι), 0 ≤ x i) :
    0 ≤ lp.ultralimitCLM ℝ U x := by
  simpa only [map_zero] using lp.ultralimitCLM_le_of_eventually_le U (x := 0) (y := x) hx

/-- Positivity of `lp.ultralimitCLM` on coordinatewise nonnegative elements of
`lp (fun _ : ι ↦ ℝ) ⊤`. -/
theorem lp.ultralimitCLM_nonneg {ι : Type*} (U : Ultrafilter ι)
    {x : lp (fun _ : ι ↦ ℝ) ⊤} (hx : ∀ i : ι, 0 ≤ x i) :
    0 ≤ lp.ultralimitCLM ℝ U x :=
  lp.ultralimitCLM_nonneg_of_eventually U (Filter.Eventually.of_forall hx)

/-- Cofinite coordinatewise monotonicity of `lp.ultralimitCLM` on `lp (fun _ : ι ↦ ℝ) ⊤` along a
free ultrafilter. -/
theorem Ultrafilter.IsFree.ultralimitCLM_le_of_cofinite_le {ι : Type*} {U : Ultrafilter ι}
    (hU : U.IsFree) {x y : lp (fun _ : ι ↦ ℝ) ⊤} (hfin : {i : ι | ¬ x i ≤ y i}.Finite) :
    lp.ultralimitCLM ℝ U x ≤ lp.ultralimitCLM ℝ U y := by
  rw [lp.ultralimitCLM_apply, lp.ultralimitCLM_apply]
  exact hU.limUnder_le_of_cofinite_le (lp.isBounded_range x) (lp.isBounded_range y) hfin

end RealOrderUltralimits
