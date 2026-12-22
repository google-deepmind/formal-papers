module

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Topology.Hyperspace.CompactLimits
public import TauCeti.Topology.Semicontinuity.GammaConvergence

/-!
# Painlevé–Kuratowski Set Convergence, Epigraphical Γ-Equivalence, and Graphical Stability

This module develops Painlevé–Kuratowski sequential set convergence (`TopologicalSpace.TendstoPK`),
its bridges with extended-real Γ-convergence (`TauCeti.TendstoGamma`) via characteristic
indicators, real epigraphs, and sublevel sets, and graphical convergence
(`VariationalAnalysis.TendstoGraphical`) of set-valued maps together with outer stability and
separable inner recovery of generalized-equation solution sets.

## Main declarations

- `TopologicalSpace.TendstoPK`, `TopologicalSpace.tendstoPK_def`, `TopologicalSpace.tendstoPK_iff`,
  `TopologicalSpace.TendstoPK.seqSetLiminf_eq`, `TopologicalSpace.TendstoPK.seqSetLimsup_eq`,
  `TopologicalSpace.TendstoPK.isClosed`, `TopologicalSpace.TendstoPK.unique`,
  `TopologicalSpace.TendstoPK.congr`, `TopologicalSpace.TendstoPK.comp`,
  `TopologicalSpace.tendstoPK_const_closure`, `IsClosed.tendstoPK_const`,
  `TopologicalSpace.tendstoPK_closure`,
  `TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto`,
  `TopologicalSpace.TendstoPK.prod`: Painlevé–Kuratowski sequential set convergence and permanence.
- `TauCeti.TendstoGamma.congr`, `VariationalAnalysis.tendstoGamma_congr`,
  `VariationalAnalysis.tendstoGamma_const_iff_lowerSemicontinuous`,
  `VariationalAnalysis.tendstoGamma_charIndicator_iff`,
  `VariationalAnalysis.tendstoGamma_iff_tendstoPK_realEpigraph`,
  `TauCeti.TendstoGamma.seqSetLimsup_sublevel_subset`,
  `TauCeti.TendstoGamma.seqSetLimsup_realSublevel_subset`,
  `TauCeti.TendstoGamma.strictSublevel_subset_seqSetLiminf`,
  `TauCeti.TendstoGamma.sublevel_subset_seqSetLiminf_of_lt`,
  `TauCeti.TendstoGamma.exists_tendsto_realSublevel_tendstoPK`: congruence, indicator and real
  epigraph equivalences, and sublevel set inclusions for Γ-convergence.
- `VariationalAnalysis.setValuedGraph`, `VariationalAnalysis.TendstoGraphical`,
  `VariationalAnalysis.TendstoGraphical.isClosed_graph`,
  `VariationalAnalysis.TendstoGraphical.unique`,
  `VariationalAnalysis.TendstoGraphical.seqSetLimsup_solution_subset`,
  `VariationalAnalysis.TendstoGraphical.seqSetLimsup_approxSolution_subset`,
  `VariationalAnalysis.TendstoGraphical.exists_tendsto_zero_subset_seqSetLiminf`,
  `VariationalAnalysis.TendstoGraphical.exists_tendsto_zero_tendstoPK`: set-valued graphs,
  graphical convergence, and generalized-equation solution set stability and recovery.

## References

* Johannes O. Royset, *Consistent approximations in composite optimization*, arXiv:2201.05250
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set TauCeti Topology

namespace TopologicalSpace

/-! ### Private Diagonalization Helpers for Separable Inner Recovery -/

private lemma exists_seq_mem_subset_closure_range
    {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    {Z : Set X} (hZ : Z.Nonempty) :
    ∃ xSeq : ℕ → X, (∀ j, xSeq j ∈ Z) ∧ Z ⊆ closure (range xSeq) := by
  have _ : Nonempty ↥Z := hZ.to_subtype
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq ↥Z
  refine ⟨fun j ↦ (u j : X), fun j ↦ (u j).property,
    fun z hz ↦ mem_closure_iff_nhds.2 fun U hU ↦ ?_⟩
  obtain ⟨j, hj⟩ := hu_dense.mem_nhds (continuous_subtypeVal.tendsto ⟨z, hz⟩ hU)
  exact ⟨(u j : X), hj, mem_range_self j⟩

private lemma exists_tendsto_zero_eventually_ge_and_le
    (N : ℕ → ℕ) {r : ℕ → ℕ → ℝ} (hr : ∀ j, Tendsto (r j) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ j, ∀ᶠ n in atTop, N j ≤ n ∧ r j n ≤ δ n := by
  classical
  let good : ℕ → ℕ → Prop := fun k n ↦ ∀ j < k, N j ≤ n ∧ r j n ≤ 1 / (k : ℝ)
  let adm : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).filter (fun k ↦ good k n)
  have h0_mem : ∀ n, 0 ∈ adm n := fun n ↦ by simp [adm, good]
  let kOf : ℕ → ℕ := fun n ↦ (adm n).max' ⟨0, h0_mem n⟩
  have hkOf_good : ∀ n, good (kOf n) n :=
    fun n ↦ (Finset.mem_filter.1 (Finset.max'_mem (adm n) ⟨0, h0_mem n⟩)).2
  have hkOf_atTop : Tendsto kOf atTop atTop := by
    refine tendsto_atTop_atTop.2 fun K ↦ ?_
    rcases eq_or_ne K 0 with rfl | hK0
    · exact ⟨0, fun n _ ↦ Nat.zero_le (kOf n)⟩
    · have hK_pos : (0 : ℝ) < 1 / (K : ℝ) := by
        have hK_cast : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK0)
        positivity
      have hev_j : ∀ j ∈ Finset.range K, ∀ᶠ n in atTop, N j ≤ n ∧ r j n ≤ 1 / (K : ℝ) :=
        fun j _ ↦ (eventually_ge_atTop (N j)).and ((hr j).eventually (Iic_mem_nhds hK_pos))
      have hev_good : ∀ᶠ n in atTop, good K n := by
        simpa only [good, Finset.mem_range] using (Finset.eventually_all (Finset.range K)).2 hev_j
      obtain ⟨M, hM⟩ := eventually_atTop.1 ((eventually_ge_atTop K).and hev_good)
      refine ⟨M, fun n hn ↦ Finset.le_max' (adm n) K ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hM n hn).1), (hM n hn).2⟩
  let δ : ℕ → ℝ := fun n ↦ if kOf n = 0 then 1 else 1 / (kOf n : ℝ)
  refine ⟨δ, fun n ↦ ?_, ?_, fun j ↦ ?_⟩
  · by_cases hk : kOf n = 0
    · simp [δ, hk]
    · simp only [δ, hk, ↓reduceIte]
      positivity
  · have hdiv : Tendsto (fun n ↦ (1 : ℝ) / (kOf n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hkOf_atTop)
    refine hdiv.congr' ((hkOf_atTop.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hk : kOf n ≠ 0 := Nat.ne_of_gt hn
    simp [δ, hk]
  · refine (hkOf_atTop.eventually_ge_atTop (j + 1)).mono fun n hn ↦ ?_
    have hk : kOf n ≠ 0 := Nat.ne_of_gt (Nat.succ_pos j |>.trans_le hn)
    have hj_lt : j < kOf n := Nat.lt_of_succ_le hn
    have hg := hkOf_good n j hj_lt
    exact ⟨hg.1, by simpa [δ, hk] using hg.2⟩

/-! ### Part 1: Painlevé–Kuratowski Sequential Set Convergence -/

section GeneralTopology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Painlevé–Kuratowski sequential convergence of a sequence of subsets `S : ℕ → Set X` to
`C : Set X`, requiring `seqSetLimsup S ⊆ C` and `C ⊆ seqSetLiminf S`. -/
@[expose] def TendstoPK (S : ℕ → Set X) (C : Set X) : Prop :=
  seqSetLimsup S ⊆ C ∧ C ⊆ seqSetLiminf S

/-- Definitional equality for `TopologicalSpace.TendstoPK`. -/
theorem tendstoPK_def (S : ℕ → Set X) (C : Set X) :
    TendstoPK S C = (seqSetLimsup S ⊆ C ∧ C ⊆ seqSetLiminf S) := rfl

/-- Logical characterization of `TopologicalSpace.TendstoPK`. -/
@[simp, grind =]
theorem tendstoPK_iff {S : ℕ → Set X} {C : Set X} :
    TendstoPK S C ↔ seqSetLimsup S ⊆ C ∧ C ⊆ seqSetLiminf S := Iff.rfl

/-- Outer-limit inclusion from `TopologicalSpace.TendstoPK`. -/
theorem TendstoPK.seqSetLimsup_subset {S : ℕ → Set X} {C : Set X} (h : TendstoPK S C) :
    seqSetLimsup S ⊆ C := h.1

/-- Inner-limit inclusion from `TopologicalSpace.TendstoPK`. -/
theorem TendstoPK.subset_seqSetLiminf {S : ℕ → Set X} {C : Set X} (h : TendstoPK S C) :
    C ⊆ seqSetLiminf S := h.2

/-- Under `TopologicalSpace.TendstoPK S C`, the Kuratowski lower limit equals `C`. -/
theorem TendstoPK.seqSetLiminf_eq {S : ℕ → Set X} {C : Set X} (h : TendstoPK S C) :
    seqSetLiminf S = C :=
  subset_antisymm ((seqSetLiminf_subset_seqSetLimsup S).trans h.1) h.2

/-- Under `TopologicalSpace.TendstoPK S C`, the Kuratowski upper limit equals `C`. -/
theorem TendstoPK.seqSetLimsup_eq {S : ℕ → Set X} {C : Set X} (h : TendstoPK S C) :
    seqSetLimsup S = C :=
  subset_antisymm h.1 (h.2.trans (seqSetLiminf_subset_seqSetLimsup S))

/-- `TopologicalSpace.TendstoPK S C` holds if and only if both Kuratowski sequential limits equal
`C`. -/
theorem tendstoPK_iff_seqSetLiminf_eq_and_seqSetLimsup_eq {S : ℕ → Set X} {C : Set X} :
    TendstoPK S C ↔ seqSetLiminf S = C ∧ seqSetLimsup S = C :=
  ⟨fun h ↦ ⟨h.seqSetLiminf_eq, h.seqSetLimsup_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.subset, h1.symm.subset⟩⟩

/-- Every Painlevé–Kuratowski limit set is closed. -/
theorem TendstoPK.isClosed {S : ℕ → Set X} {C : Set X} (h : TendstoPK S C) : IsClosed C :=
  h.seqSetLiminf_eq ▸ isClosed_seqSetLiminf S

/-- Uniqueness of Painlevé–Kuratowski sequential set limits. -/
theorem TendstoPK.unique {S : ℕ → Set X} {C D : Set X}
    (hC : TendstoPK S C) (hD : TendstoPK S D) : C = D :=
  hC.seqSetLiminf_eq.symm.trans hD.seqSetLiminf_eq

/-- Eventual equality of set sequences preserves `TopologicalSpace.TendstoPK`. -/
theorem TendstoPK.congr {S T : ℕ → Set X} {C : Set X}
    (hST : ∀ᶠ n in atTop, S n = T n) (h : TendstoPK S C) : TendstoPK T C :=
  ⟨(seqSetLimsup_mono (hST.mono fun _ hn ↦ hn.symm.subset)).trans h.1,
    h.2.trans (seqSetLiminf_mono (hST.mono fun _ hn ↦ hn.subset))⟩

/-- Equivalence of `TopologicalSpace.TendstoPK` along eventually equal set sequences. -/
theorem tendstoPK_congr_iff {S T : ℕ → Set X} {C : Set X}
    (hST : ∀ᶠ n in atTop, S n = T n) : TendstoPK S C ↔ TendstoPK T C :=
  ⟨TendstoPK.congr hST, TendstoPK.congr (hST.mono fun _ hn ↦ hn.symm)⟩

/-- `TopologicalSpace.TendstoPK` is preserved along any reindexing `φ : ℕ → ℕ` tending to
infinity. -/
theorem TendstoPK.comp_tendsto {S : ℕ → Set X} {C : Set X} (h : TendstoPK S C) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : TendstoPK (fun k ↦ S (φ k)) C := by
  refine ⟨fun x hx ↦ h.1 (mem_seqSetLimsup_iff.2 fun U hU ↦ frequently_atTop.2 fun N ↦ ?_),
    fun x hx ↦ mem_seqSetLiminf_iff.2 fun U hU ↦
      hφ.eventually (mem_seqSetLiminf_iff.1 (h.2 hx) U hU)⟩
  obtain ⟨k, hkU, hkN⟩ :=
    ((mem_seqSetLimsup_iff.1 hx U hU).and_eventually (hφ.eventually_ge_atTop N)).exists
  exact ⟨φ k, hkN, hkU⟩

/-- `TopologicalSpace.TendstoPK` passes to subsequences along strictly increasing maps
`φ : ℕ → ℕ`. -/
theorem TendstoPK.comp {S : ℕ → Set X} {C : Set X} (h : TendstoPK S C) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : TendstoPK (fun k ↦ S (φ k)) C :=
  h.comp_tendsto hφ.tendsto_atTop

/-- Every constant sequence `fun _ ↦ C` Painlevé–Kuratowski converges to `closure C`. -/
theorem tendstoPK_const_closure (C : Set X) : TendstoPK (fun _ ↦ C) (closure C) := by
  simp [tendstoPK_iff]

end GeneralTopology

end TopologicalSpace

namespace IsClosed

/-- A constant sequence of a closed set `C` Painlevé–Kuratowski converges to `C`. -/
theorem tendstoPK_const {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsClosed C) :
    TopologicalSpace.TendstoPK (fun _ ↦ C) C := by
  simpa only [hC.closure_eq] using TopologicalSpace.tendstoPK_const_closure C

end IsClosed

namespace TopologicalSpace

section GeneralTopology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Replacing each set `S n` by its closure leaves `TopologicalSpace.TendstoPK` unchanged. -/
theorem tendstoPK_closure {S : ℕ → Set X} {C : Set X} :
    TendstoPK (fun n ↦ closure (S n)) C ↔ TendstoPK S C := by simp [tendstoPK_iff]

/-- The Kuratowski sequential lower limit commutes with binary products of sets. -/
theorem seqSetLiminf_prod (S : ℕ → Set X) (T : ℕ → Set Y) :
    seqSetLiminf (fun n ↦ S n ×ˢ T n) = seqSetLiminf S ×ˢ seqSetLiminf T := by
  ext ⟨x, y⟩; simp only [mem_seqSetLiminf_iff, mem_prod]
  refine ⟨fun h ↦ ⟨fun U hU ↦ ?_, fun V hV ↦ ?_⟩, fun ⟨hx, hy⟩ W hW ↦ ?_⟩
  · exact (h (U ×ˢ univ) (prod_mem_nhds hU univ_mem)).mono
      fun _ ⟨p, hpU, hpS⟩ ↦ ⟨p.1, hpU.1, hpS.1⟩
  · exact (h (univ ×ˢ V) (prod_mem_nhds univ_mem hV)).mono
      fun _ ⟨p, hpV, hpS⟩ ↦ ⟨p.2, hpV.2, hpS.2⟩
  · obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
    exact ((hx U hU).and (hy V hV)).mono fun _ ⟨⟨a, haU, haS⟩, ⟨b, hbV, hbT⟩⟩ ↦
      ⟨(a, b), hUV ⟨haU, hbV⟩, haS, hbT⟩

/-- The Kuratowski sequential upper limit of a product sequence is contained in the product of
the upper limits. -/
theorem seqSetLimsup_prod_subset (S : ℕ → Set X) (T : ℕ → Set Y) :
    seqSetLimsup (fun n ↦ S n ×ˢ T n) ⊆ seqSetLimsup S ×ˢ seqSetLimsup T := by
  rintro ⟨x, y⟩ h
  simp only [mem_prod, mem_seqSetLimsup_iff] at h ⊢
  exact ⟨fun U hU ↦ (h (U ×ˢ univ) (prod_mem_nhds hU univ_mem)).mono
      fun _ ⟨p, hpU, hpS⟩ ↦ ⟨p.1, hpU.1, hpS.1⟩,
    fun V hV ↦ (h (univ ×ˢ V) (prod_mem_nhds univ_mem hV)).mono
      fun _ ⟨p, hpV, hpS⟩ ↦ ⟨p.2, hpV.2, hpS.2⟩⟩

/-- Product stability of `TopologicalSpace.TendstoPK`: if `S` converges to `C` and `T` converges
to `D`, then `fun n ↦ S n ×ˢ T n` converges to `C ×ˢ D`. -/
theorem TendstoPK.prod {S : ℕ → Set X} {C : Set X} {T : ℕ → Set Y} {D : Set Y}
    (hS : TendstoPK S C) (hT : TendstoPK T D) :
    TendstoPK (fun n ↦ S n ×ˢ T n) (C ×ˢ D) :=
  ⟨(seqSetLimsup_prod_subset S T).trans (Set.prod_mono hS.1 hT.1),
    (Set.prod_mono hS.2 hT.2).trans (seqSetLiminf_prod S T).symm.subset⟩

end GeneralTopology

section FirstCountable

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

/-- Sequential characterization of `TopologicalSpace.TendstoPK` in a first-countable space:
every subsequential limit of selections from `S` belongs to `C`, and every point of `C` is the
limit of a sequence eventually in `S`. -/
theorem tendstoPK_iff_forall_subseq_and_exists_tendsto {S : ℕ → Set X} {C : Set X} :
    TendstoPK S C ↔
      (∀ (x : X) (φ : ℕ → ℕ) (u : ℕ → X),
        StrictMono φ → Tendsto u atTop (𝓝 x) → (∀ k, u k ∈ S (φ k)) → x ∈ C) ∧
      (∀ x ∈ C, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, u n ∈ S n) := by
  rw [tendstoPK_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun h x φ u hφ hu huS ↦ h (mem_seqSetLimsup_iff_exists_subseq.2 ⟨φ, u, hφ, hu, huS⟩),
      fun h x hx ↦ ?_⟩
    obtain ⟨φ, u, hφ, hu, huS⟩ := mem_seqSetLimsup_iff_exists_subseq.1 hx
    exact h x φ u hφ hu huS
  · exact ⟨fun h x hx ↦ mem_seqSetLiminf_iff_exists_tendsto.1 (h hx),
      fun h x hx ↦ mem_seqSetLiminf_iff_exists_tendsto.2 (h x hx)⟩

end FirstCountable

section Witnesses

-- Positive non-constant witness on `ℝ`: the singleton sequence `{1 / (n + 1)}` converges in the
-- Painlevé–Kuratowski sense to `{0}`.
example :
    ∃ (S : ℕ → Set ℝ) (C : Set ℝ), TendstoPK S C ∧ S 0 ≠ C ∧ C.Nonempty := by
  let S : ℕ → Set ℝ := fun n ↦ {1 / ((n : ℝ) + 1)}
  refine ⟨S, {0}, ?_, ?_, singleton_nonempty 0⟩
  · rw [tendstoPK_iff_forall_subseq_and_exists_tendsto]
    refine ⟨fun x φ u hφ hu huS ↦ ?_, fun x hx ↦ ?_⟩
    · have hu_eq : u = fun k ↦ 1 / ((φ k : ℝ) + 1) :=
        funext fun k ↦ mem_singleton_iff.1 (huS k)
      have h0 : Tendsto u atTop (𝓝 0) :=
        hu_eq ▸ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      exact mem_singleton_iff.2 (tendsto_nhds_unique hu h0)
    · rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨fun n ↦ 1 / ((n : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ mem_singleton _⟩
  · intro heq
    have h1 : (1 : ℝ) ∈ S 0 := by simp [S]
    have hmem : (1 : ℝ) ∈ ({0} : Set ℝ) := heq ▸ h1
    exact one_ne_zero (mem_singleton_iff.1 hmem)

-- Negative witness on `ℝ`: the alternating sequence `{0}, {1}, {0}, ...` admits no
-- Painlevé–Kuratowski limit, and the open interval `Ioo 0 1` fails to be the limit of its constant
-- sequence.
example :
    (∃ S : ℕ → Set ℝ, ∀ C : Set ℝ, ¬ TendstoPK S C) ∧
      ¬ TendstoPK (fun _ ↦ Set.Ioo (0 : ℝ) 1) (Set.Ioo 0 1) := by
  refine ⟨⟨fun n ↦ if Even n then {0} else {1}, fun C hC ↦ ?_⟩, fun hIoo ↦ ?_⟩
  · exact seqSetLiminf_ne_seqSetLimsup_real_witness.2.2
      (hC.seqSetLiminf_eq.trans hC.seqSetLimsup_eq.symm)
  · have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 := hIoo.isClosed.closure_eq
    rw [closure_Ioo zero_ne_one] at hcl
    have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hcl ▸ left_mem_Icc.2 zero_le_one
    exact lt_irrefl 0 h0.1

end Witnesses

end TopologicalSpace

/-! ### Part 2: Γ-Convergence Congruence, Indicators, Epigraphs, and Sublevel Sets -/

namespace TauCeti.TendstoGamma

section GeneralTopology

variable {X : Type*} [TopologicalSpace X]

/-- Eventual equality of functionals and equality of limits preserve `TauCeti.TendstoGamma`. -/
theorem congr {F G : ℕ → X → EReal} {f g : X → EReal}
    (hFG : ∀ᶠ n in atTop, F n = G n) (hfg : f = g) (h : TendstoGamma F f) :
    TendstoGamma G g where
  le_liminf x u hu :=
    hfg ▸ (h.le_liminf hu).trans_eq (liminf_congr (hFG.mono fun n hn ↦ congrFun hn (u n)))
  exists_tendsto_limsup_le x := by
    obtain ⟨u, hu, hle⟩ := h.exists_tendsto_limsup_le x
    exact ⟨u, hu, (limsup_congr (hFG.mono fun n hn ↦ congrFun hn (u n))).symm.trans_le (hfg ▸ hle)⟩

/-- Inner level-set stability under `TauCeti.TendstoGamma`: if `F` Γ-converges to `f` and
`β n → b` in `EReal`, every strict sublevel point `f x < b` lies in the Kuratowski lower limit of
`{x | F n x ≤ β n}`. -/
theorem strictSublevel_subset_seqSetLiminf {F : ℕ → X → EReal} {f : X → EReal}
    (h : TendstoGamma F f) {β : ℕ → EReal} {b : EReal} (hβ : Tendsto β atTop (𝓝 b)) :
    {x | f x < b} ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ {x | F n x ≤ β n}) := by
  intro x hx
  obtain ⟨c, hfc, hcb⟩ := exists_between (show f x < b from hx)
  obtain ⟨u, hu, hlim⟩ := h.exists_tendsto_limsup_le x
  have hevF : ∀ᶠ n in atTop, F n (u n) < c := eventually_lt_of_limsup_lt (hlim.trans_lt hfc)
  have hevβ : ∀ᶠ n in atTop, c < β n := hβ.eventually (Ioi_mem_nhds hcb)
  exact TopologicalSpace.mem_seqSetLiminf_iff.2 fun U hU ↦
    ((hu.eventually hU).and (hevF.and hevβ)).mono fun n ⟨hnU, hnF, hnβ⟩ ↦
      ⟨u n, hnU, (hnF.trans hnβ).le⟩

/-- Inner level-set stability at a fixed threshold `b : EReal`: `{x | f x < b}` is contained in
the Kuratowski lower limit of `{x | F n x ≤ b}`. -/
theorem strictSublevel_subset_seqSetLiminf_const {F : ℕ → X → EReal} {f : X → EReal}
    (h : TendstoGamma F f) (b : EReal) :
    {x | f x < b} ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ {x | F n x ≤ b}) :=
  h.strictSublevel_subset_seqSetLiminf tendsto_const_nhds

/-- Whenever `a < b` in `EReal` and `F` Γ-converges to `f`, the sublevel set `{x | f x ≤ a}` is
contained in the Kuratowski lower limit of `{x | F n x ≤ b}`. -/
theorem sublevel_subset_seqSetLiminf_of_lt {F : ℕ → X → EReal} {f : X → EReal}
    (h : TendstoGamma F f) {a b : EReal} (hab : a < b) :
    {x | f x ≤ a} ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ {x | F n x ≤ b}) :=
  fun _ hx ↦ h.strictSublevel_subset_seqSetLiminf_const b (hx.trans_lt hab)

end GeneralTopology

end TauCeti.TendstoGamma

namespace VariationalAnalysis

/-- Pointwise eventual congruence equivalence for `TauCeti.TendstoGamma`. -/
theorem tendstoGamma_congr {X : Type*} [TopologicalSpace X] {F G : ℕ → X → EReal} {f : X → EReal}
    (hFG : ∀ᶠ n in atTop, ∀ x, F n x = G n x) :
    TendstoGamma F f ↔ TendstoGamma G f := by
  have hFG' : ∀ᶠ n in atTop, F n = G n := hFG.mono fun _ hn ↦ funext hn
  exact ⟨TendstoGamma.congr hFG' rfl, TendstoGamma.congr (hFG'.mono fun _ hn ↦ hn.symm) rfl⟩

section FirstCountable

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

/-- On a first-countable space, a constant sequence `fun _ ↦ f` Γ-converges to `f` if and only if
`f` is lower semicontinuous. -/
theorem tendstoGamma_const_iff_lowerSemicontinuous {f : X → EReal} :
    TendstoGamma (fun _ ↦ f) f ↔ LowerSemicontinuous f :=
  ⟨TendstoGamma.lowerSemicontinuous, LowerSemicontinuous.tendstoGamma_const⟩

/-- On a first-countable space, characteristic indicators `charIndicator (S n)` Γ-converge to
`charIndicator C` if and only if `S` converges in the Painlevé–Kuratowski sense to `C`. -/
theorem tendstoGamma_charIndicator_iff {S : ℕ → Set X} {C : Set X} :
    TendstoGamma (fun n ↦ VariationalAnalysis.charIndicator (S n))
      (VariationalAnalysis.charIndicator C) ↔ TopologicalSpace.TendstoPK S C := by
  rw [TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto]
  refine ⟨fun h ↦ ⟨fun x φ u hφ hu huS ↦ ?_, fun x hxC ↦ ?_⟩, fun ⟨hsup, hinf⟩ ↦ ⟨?_, ?_⟩⟩
  · have hle := (h.comp hφ.tendsto_atTop).le_liminf hu
    have heq : (fun k ↦ VariationalAnalysis.charIndicator (S (φ k)) (u k)) = fun _ ↦ (0 : EReal) :=
      funext fun k ↦ VariationalAnalysis.charIndicator_of_mem (huS k)
    rw [heq, liminf_const] at hle
    by_contra hxC
    rw [VariationalAnalysis.charIndicator_of_notMem hxC, top_le_iff] at hle
    exact EReal.zero_ne_top hle
  · obtain ⟨u, hu, hlim⟩ := h.exists_tendsto_limsup_le x
    rw [VariationalAnalysis.charIndicator_of_mem hxC] at hlim
    have hev : ∀ᶠ n in atTop, VariationalAnalysis.charIndicator (S n) (u n) < 1 :=
      eventually_lt_of_limsup_lt (hlim.trans_lt zero_lt_one)
    refine ⟨u, hu, hev.mono fun n hn ↦ ?_⟩
    by_contra hnot
    rw [VariationalAnalysis.charIndicator_of_notMem hnot] at hn
    exact not_top_lt hn
  · intro x u hu
    by_cases hxC : x ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hxC]
      exact (liminf_const (0 : EReal)).symm.trans_le
        (liminf_le_liminf (Eventually.of_forall fun n ↦
          VariationalAnalysis.charIndicator_nonneg (S n) (u n)))
    · have hev_not : ∀ᶠ n in atTop, u n ∉ S n := by
        by_contra hnot
        have hfreq : ∃ᶠ n in atTop, u n ∈ S n := by simpa only [not_eventually, not_not] using hnot
        obtain ⟨φ, hφ, hφS⟩ := extraction_of_frequently_atTop hfreq
        exact hxC (hsup x φ (u ∘ φ) hφ (hu.comp hφ.tendsto_atTop) hφS)
      have hev_top : ∀ᶠ n in atTop, VariationalAnalysis.charIndicator (S n) (u n) = ⊤ :=
        hev_not.mono fun n hn ↦ VariationalAnalysis.charIndicator_of_notMem hn
      rw [liminf_congr hev_top, liminf_const]
      exact le_top
  · intro x
    by_cases hxC : x ∈ C
    · obtain ⟨u, hu, hevS⟩ := hinf x hxC
      refine ⟨u, hu, ?_⟩
      have hev0 : ∀ᶠ n in atTop, VariationalAnalysis.charIndicator (S n) (u n) = 0 :=
        hevS.mono fun n hn ↦ VariationalAnalysis.charIndicator_of_mem hn
      rw [limsup_congr hev0, limsup_const, VariationalAnalysis.charIndicator_of_mem hxC]
    · exact ⟨fun _ ↦ x, tendsto_const_nhds, by
        rw [VariationalAnalysis.charIndicator_of_notMem hxC]; exact le_top⟩

/-- Epigraphical characterization of Γ-convergence on a first-countable space: `F` Γ-converges to
`f` if and only if the real epigraphs `{p : X × ℝ | F n p.1 ≤ p.2}` Painlevé–Kuratowski converge
to `{p : X × ℝ | f p.1 ≤ p.2}` in `X × ℝ`. -/
theorem tendstoGamma_iff_tendstoPK_realEpigraph {F : ℕ → X → EReal} {f : X → EReal} :
    TendstoGamma F f ↔
      TopologicalSpace.TendstoPK (fun n ↦ {p : X × ℝ | F n p.1 ≤ (p.2 : EReal)})
        {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  classical
  rw [TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto]
  refine ⟨fun h ↦ ⟨fun ⟨x, r⟩ φ q hφ hq hqS ↦ ?_, fun ⟨x, r⟩ hxr ↦ ?_⟩,
    fun ⟨hsup, hinf⟩ ↦ ⟨?_, gammaLimsup_le_iff.1 fun x ↦ ?_⟩⟩
  · have hq1 : Tendsto (fun k ↦ (q k).1) atTop (𝓝 x) := (continuous_fst.tendsto (x, r)).comp hq
    have hq2 : Tendsto (fun k ↦ ((q k).2 : EReal)) atTop (𝓝 (r : EReal)) :=
      EReal.tendsto_coe.2 ((continuous_snd.tendsto (x, r)).comp hq)
    calc
      f x ≤ liminf (fun k ↦ F (φ k) (q k).1) atTop := (h.comp hφ.tendsto_atTop).le_liminf hq1
      _ ≤ liminf (fun k ↦ ((q k).2 : EReal)) atTop :=
          liminf_le_liminf (Eventually.of_forall hqS)
      _ = (r : EReal) := hq2.liminf_eq
  · obtain ⟨u, hu, hlim⟩ := h.exists_tendsto_limsup_le x
    have hlim_r : limsup (fun n ↦ F n (u n)) atTop ≤ (r : EReal) := hlim.trans hxr
    let s : ℕ → ℝ := fun n ↦ if F n (u n) ≤ (r : EReal) then r else (F n (u n)).toReal
    have hs_lim : Tendsto s atTop (𝓝 r) := by
      refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
      have hlt : limsup (fun n ↦ F n (u n)) atTop < ((r + ε : ℝ) : EReal) :=
        hlim_r.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r hε))
      obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt)
      refine ⟨N, fun n hn ↦ ?_⟩
      by_cases hle : F n (u n) ≤ (r : EReal)
      · simp [s, hle, hε]
      · have hgt : (r : EReal) < F n (u n) := lt_of_not_ge hle
        have hbot : F n (u n) ≠ ⊥ := (EReal.bot_lt_coe r |>.trans hgt).ne'
        have htop : F n (u n) ≠ ⊤ := ne_top_of_lt (hN n hn)
        have hcoe : ((F n (u n)).toReal : EReal) = F n (u n) := EReal.coe_toReal htop hbot
        have hr_lt : r < (F n (u n)).toReal := EReal.coe_lt_coe_iff.1 (hcoe.symm ▸ hgt)
        have h_lt_re : (F n (u n)).toReal < r + ε := EReal.coe_lt_coe_iff.1 (hcoe.symm ▸ hN n hn)
        simp only [s, hle, ↓reduceIte, Real.dist_eq]
        rw [abs_of_pos (sub_pos.2 hr_lt)]
        linarith
    have hev_top : ∀ᶠ n in atTop, F n (u n) < ((r + 1 : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt (hlim_r.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one r)))
    refine ⟨fun n ↦ (u n, s n), hu.prodMk_nhds hs_lim, hev_top.mono fun n hn ↦ ?_⟩
    by_cases hle : F n (u n) ≤ (r : EReal)
    · simp [s, hle]
    · have hgt : (r : EReal) < F n (u n) := lt_of_not_ge hle
      have hbot : F n (u n) ≠ ⊥ := (EReal.bot_lt_coe r |>.trans hgt).ne'
      simp only [mem_ofPred_eq, s, hle, ↓reduceIte]
      exact (EReal.coe_toReal (ne_top_of_lt hn) hbot).symm.le
  · intro x u hu
    by_contra! hlt
    obtain ⟨r, hlt_r, hr_fx⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hfreq : ∃ᶠ n in atTop, F n (u n) < (r : EReal) :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_r
    obtain ⟨φ, hφ, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
    have hmem : (x, r) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} :=
      hsup (x, r) φ (fun k ↦ (u (φ k), r)) hφ
        ((hu.comp hφ.tendsto_atTop).prodMk_nhds tendsto_const_nhds) fun k ↦ (hφ_lt k).le
    exact hr_fx.not_ge hmem
  · have hbound : ∀ r : ℝ, f x ≤ (r : EReal) → gammaLimsup F x ≤ (r : EReal) := fun r hxr ↦ by
      obtain ⟨q, hq, hev⟩ := hinf (x, r) hxr
      have hq1 : Tendsto (fun n ↦ (q n).1) atTop (𝓝 x) := (continuous_fst.tendsto (x, r)).comp hq
      have hq2 : Tendsto (fun n ↦ ((q n).2 : EReal)) atTop (𝓝 (r : EReal)) :=
        EReal.tendsto_coe.2 ((continuous_snd.tendsto (x, r)).comp hq)
      exact (gammaLimsup_le_limsup hq1).trans ((limsup_le_limsup hev).trans_eq hq2.limsup_eq)
    induction hfx : f x with
    | top => exact le_top
    | coe r => exact hbound r hfx.le
    | bot =>
      by_contra! hlt
      obtain ⟨r, -, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      exact hr_lt.not_ge (hbound r (hfx ▸ bot_le))

end FirstCountable

end VariationalAnalysis

namespace TauCeti.TendstoGamma

open TopologicalSpace VariationalAnalysis

section FirstCountable

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

/-- Outer level-set stability under `TauCeti.TendstoGamma`: on a first-countable space, if `F`
Γ-converges to `f` and `α n → a` in `EReal`, then the Kuratowski upper limit of
`{x | F n x ≤ α n}` is contained in `{x | f x ≤ a}`. -/
theorem seqSetLimsup_sublevel_subset {F : ℕ → X → EReal} {f : X → EReal}
    (h : TendstoGamma F f) {α : ℕ → EReal} {a : EReal} (hα : Tendsto α atTop (𝓝 a)) :
    TopologicalSpace.seqSetLimsup (fun n ↦ {x | F n x ≤ α n}) ⊆ {x | f x ≤ a} := by
  intro x hx
  obtain ⟨φ, u, hφ, hu, huS⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hx
  calc
    f x ≤ liminf (fun k ↦ F (φ k) (u k)) atTop := (h.comp hφ.tendsto_atTop).le_liminf hu
    _ ≤ liminf (fun k ↦ α (φ k)) atTop := liminf_le_liminf (Eventually.of_forall huS)
    _ = a := (hα.comp hφ.tendsto_atTop).liminf_eq

/-- Outer level-set stability at a fixed threshold `a : EReal` on a first-countable space. -/
theorem seqSetLimsup_sublevel_const_subset {F : ℕ → X → EReal} {f : X → EReal}
    (h : TendstoGamma F f) (a : EReal) :
    TopologicalSpace.seqSetLimsup (fun n ↦ {x | F n x ≤ a}) ⊆ {x | f x ≤ a} :=
  h.seqSetLimsup_sublevel_subset tendsto_const_nhds

/-- Real-level specialization of `TauCeti.TendstoGamma.seqSetLimsup_sublevel_subset`. -/
theorem seqSetLimsup_realSublevel_subset {F : ℕ → X → EReal} {f : X → EReal}
    (h : TendstoGamma F f) {α : ℕ → ℝ} {r : ℝ} (hα : Tendsto α atTop (𝓝 r)) :
    TopologicalSpace.seqSetLimsup (fun n ↦ {x | F n x ≤ (α n : EReal)}) ⊆
      {x | f x ≤ (r : EReal)} :=
  h.seqSetLimsup_sublevel_subset (EReal.tendsto_coe.2 hα)

end FirstCountable

section SeparableSublevelRecovery

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]

/-- On a separable pseudometric space, if `F` Γ-converges to `f`, then for every real level `r`
there exists a sequence `α : ℕ → ℝ` converging to `r` from above such that the sublevel sets
`{x | F n x ≤ α n}` Painlevé–Kuratowski converge to `{x | f x ≤ r}`. -/
theorem exists_tendsto_realSublevel_tendstoPK {F : ℕ → X → EReal} {f : X → EReal}
    (h : TendstoGamma F f) (r : ℝ) :
    ∃ α : ℕ → ℝ, (∀ n, r ≤ α n) ∧ Tendsto α atTop (𝓝 r) ∧
      TopologicalSpace.TendstoPK (fun n ↦ {x | F n x ≤ (α n : EReal)})
        {x | f x ≤ (r : EReal)} := by
  let Z : Set X := {x | f x ≤ (r : EReal)}
  rcases Z.eq_empty_or_nonempty with hZ | hZne
  · refine ⟨fun _ ↦ r, fun _ ↦ le_rfl, tendsto_const_nhds,
      h.seqSetLimsup_realSublevel_subset tendsto_const_nhds, ?_⟩
    simpa only [Z, hZ] using empty_subset _
  · obtain ⟨xSeq, hxZ, hZ_cl⟩ := exists_seq_mem_subset_closure_range hZne
    have hepi := (tendstoGamma_iff_tendstoPK_realEpigraph.1 h).subset_seqSetLiminf
    have hex : ∀ j, ∃ q : ℕ → X × ℝ, Tendsto q atTop (𝓝 (xSeq j, r)) ∧
        ∃ N : ℕ, ∀ n ≥ N, F n (q n).1 ≤ ((q n).2 : EReal) := fun j ↦ by
      have hj_epi : (xSeq j, r) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := hxZ j
      obtain ⟨q, hq, hev⟩ :=
        TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.1 (hepi hj_epi)
      exact ⟨q, hq, eventually_atTop.1 hev⟩
    choose q hq N hN using hex
    have hr_diff : ∀ j, Tendsto (fun n ↦ (q j n).2 - r) atTop (𝓝 0) := fun j ↦ by
      simpa only [sub_self, Function.comp_apply] using
        ((continuous_snd.tendsto (xSeq j, r)).comp (hq j)).sub (tendsto_const_nhds (x := r))
    obtain ⟨δ, hδ_nn, hδ_lim, hδ_ev⟩ := exists_tendsto_zero_eventually_ge_and_le N hr_diff
    let α : ℕ → ℝ := fun n ↦ r + δ n
    have hα_lim : Tendsto α atTop (𝓝 r) := by
      simpa only [α, add_zero] using (tendsto_const_nhds (x := r)).add hδ_lim
    refine ⟨α, fun n ↦ le_add_of_nonneg_right (hδ_nn n), hα_lim,
      h.seqSetLimsup_realSublevel_subset hα_lim, ?_⟩
    refine hZ_cl.trans (closure_minimal ?_ (TopologicalSpace.isClosed_seqSetLiminf _))
    rintro _ ⟨j, rfl⟩
    refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.2
      ⟨fun n ↦ (q j n).1, (continuous_fst.tendsto (xSeq j, r)).comp (hq j), ?_⟩
    refine (hδ_ev j).mono fun n ⟨hnN, hn_le⟩ ↦ ?_
    have hle_α : (q j n).2 ≤ α n := by dsimp [α]; linarith
    exact (hN j n hnN).trans (EReal.coe_le_coe_iff.2 hle_α)

end SeparableSublevelRecovery

end TauCeti.TendstoGamma

/-! ### Part 3: Set-Valued Graphs, Graphical Convergence, and Solution Stability -/

namespace VariationalAnalysis

open TopologicalSpace

section GraphDefs

variable {X Y : Type*}

/-- The graph `{p : X × Y | p.2 ∈ S p.1}` of a set-valued mapping `S : X → Set Y`. -/
@[expose] def setValuedGraph (S : X → Set Y) : Set (X × Y) := {p | p.2 ∈ S p.1}

/-- Definitional equality for `VariationalAnalysis.setValuedGraph`. -/
theorem setValuedGraph_def (S : X → Set Y) : setValuedGraph S = {p | p.2 ∈ S p.1} := rfl

/-- Membership characterization for `VariationalAnalysis.setValuedGraph`. -/
@[simp, grind =]
theorem mem_setValuedGraph_iff {S : X → Set Y} {p : X × Y} :
    p ∈ setValuedGraph S ↔ p.2 ∈ S p.1 := Iff.rfl

/-- The graph of the empty-valued correspondence is empty. -/
@[simp]
theorem setValuedGraph_empty : setValuedGraph (fun (_ : X) ↦ (∅ : Set Y)) = ∅ := by ext p; simp

/-- The graph of the universal-valued correspondence is `Set.univ`. -/
@[simp]
theorem setValuedGraph_univ : setValuedGraph (fun (_ : X) ↦ (Set.univ : Set Y)) = Set.univ := by
  ext p; simp

end GraphDefs

section GraphicalConvergence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Graphical convergence of a sequence of set-valued mappings `S : ℕ → X → Set Y` to
`T : X → Set Y`, defined as Painlevé–Kuratowski convergence of their graphs in `X × Y`. -/
@[expose] def TendstoGraphical (S : ℕ → X → Set Y) (T : X → Set Y) : Prop :=
  TopologicalSpace.TendstoPK (fun n ↦ setValuedGraph (S n)) (setValuedGraph T)

/-- Definitional equality for `VariationalAnalysis.TendstoGraphical`. -/
theorem tendstoGraphical_def (S : ℕ → X → Set Y) (T : X → Set Y) :
    TendstoGraphical S T =
      TopologicalSpace.TendstoPK (fun n ↦ setValuedGraph (S n)) (setValuedGraph T) := rfl

/-- Logical characterization of `VariationalAnalysis.TendstoGraphical`. -/
@[simp, grind =]
theorem tendstoGraphical_iff {S : ℕ → X → Set Y} {T : X → Set Y} :
    TendstoGraphical S T ↔
      TopologicalSpace.TendstoPK (fun n ↦ setValuedGraph (S n)) (setValuedGraph T) := Iff.rfl

/-- Every graphical limit mapping `T` has a closed graph in `X × Y`. -/
theorem TendstoGraphical.isClosed_graph {S : ℕ → X → Set Y} {T : X → Set Y}
    (h : TendstoGraphical S T) : IsClosed (setValuedGraph T) :=
  TopologicalSpace.TendstoPK.isClosed h

/-- Uniqueness of graphical limit mappings. -/
theorem TendstoGraphical.unique {S : ℕ → X → Set Y} {T₁ T₂ : X → Set Y}
    (h₁ : TendstoGraphical S T₁) (h₂ : TendstoGraphical S T₂) : T₁ = T₂ := by
  ext x y; exact Set.ext_iff.1 (TopologicalSpace.TendstoPK.unique h₁ h₂) (x, y)

/-- Eventual equality of mapping sequences preserves `VariationalAnalysis.TendstoGraphical`. -/
theorem TendstoGraphical.congr {S₁ S₂ : ℕ → X → Set Y} {T : X → Set Y}
    (hS : ∀ᶠ n in atTop, S₁ n = S₂ n) (h : TendstoGraphical S₁ T) :
    TendstoGraphical S₂ T :=
  TopologicalSpace.TendstoPK.congr (hS.mono fun _ hn ↦ congrArg setValuedGraph hn) h

/-- Equivalence of `VariationalAnalysis.TendstoGraphical` along eventually equal sequences. -/
theorem tendstoGraphical_congr_iff {S₁ S₂ : ℕ → X → Set Y} {T : X → Set Y}
    (hS : ∀ᶠ n in atTop, S₁ n = S₂ n) :
    TendstoGraphical S₁ T ↔ TendstoGraphical S₂ T :=
  ⟨TendstoGraphical.congr hS, TendstoGraphical.congr (hS.mono fun _ hn ↦ hn.symm)⟩

/-- `VariationalAnalysis.TendstoGraphical` passes to subsequences along strictly increasing maps
`φ : ℕ → ℕ`. -/
theorem TendstoGraphical.comp {S : ℕ → X → Set Y} {T : X → Set Y}
    (h : TendstoGraphical S T) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoGraphical (fun k ↦ S (φ k)) T :=
  TopologicalSpace.TendstoPK.comp h hφ

end GraphicalConvergence

end VariationalAnalysis

namespace IsClosed

/-- A constant sequence of a set-valued mapping `T` with closed graph converges graphically to
`T`. -/
theorem tendstoGraphical_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : X → Set Y} (hT : IsClosed (VariationalAnalysis.setValuedGraph T)) :
    VariationalAnalysis.TendstoGraphical (fun _ ↦ T) T :=
  hT.tendstoPK_const

end IsClosed

namespace VariationalAnalysis

open TopologicalSpace

section GraphicalConvergence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Outer stability of generalized-equation solution sets along a convergent perturbation sequence:
if `S` converges graphically to `T` and `y n → y₀`, then the Kuratowski upper limit of
`{x | y n ∈ S n x}` is contained in `{x | y₀ ∈ T x}`. -/
theorem TendstoGraphical.seqSetLimsup_solution_subset {S : ℕ → X → Set Y} {T : X → Set Y}
    (h : TendstoGraphical S T) {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀)) :
    TopologicalSpace.seqSetLimsup (fun n ↦ {x | y n ∈ S n x}) ⊆ {x | y₀ ∈ T x} := by
  intro x hx
  suffices hmem : (x, y₀) ∈ TopologicalSpace.seqSetLimsup (fun n ↦ setValuedGraph (S n)) from
    h.1 hmem
  rw [TopologicalSpace.mem_seqSetLimsup_iff] at hx ⊢
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  refine ((hx U hU).and_eventually (hy.eventually hV)).mono fun n ⟨⟨z, hzU, hzS⟩, hynV⟩ ↦ ?_
  exact ⟨(z, y n), hUV ⟨hzU, hynV⟩, hzS⟩

end GraphicalConvergence

section NormedSolutionStability

/-- Outer stability of norm-tolerance approximate solution sets: if `S` converges graphically to
`T` and `δ n → 0`, then the Kuratowski upper limit of `{x | ∃ v ∈ S n x, ‖v‖ ≤ δ n}` is contained
in `{x | 0 ∈ T x}`. -/
theorem TendstoGraphical.seqSetLimsup_approxSolution_subset
    {X Y : Type*} [TopologicalSpace X] [SeminormedAddCommGroup Y]
    {S : ℕ → X → Set Y} {T : X → Set Y} (h : TendstoGraphical S T)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    TopologicalSpace.seqSetLimsup (fun n ↦ {x | ∃ v ∈ S n x, ‖v‖ ≤ δ n}) ⊆ {x | 0 ∈ T x} := by
  intro x hx
  suffices hmem : (x, (0 : Y)) ∈ TopologicalSpace.seqSetLimsup (fun n ↦ setValuedGraph (S n)) from
    h.1 hmem
  rw [TopologicalSpace.mem_seqSetLimsup_iff] at hx ⊢
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hevδ : ∀ᶠ n in atTop, δ n < ε := hδ.eventually (Iio_mem_nhds hε)
  refine ((hx U hU).and_eventually hevδ).mono fun n ⟨⟨z, hzU, v, hvS, hvδ⟩, hnε⟩ ↦ ?_
  have hvV : v ∈ V :=
    hball (by simpa only [Metric.mem_ball, dist_zero_right] using hvδ.trans_lt hnε)
  exact ⟨(z, v), hUV ⟨hzU, hvV⟩, hvS⟩

/-- Inner recovery of generalized-equation solution sets on a separable pseudometric domain: if `S`
converges graphically to `T`, there exist nonnegative tolerances `δ n → 0` such that
`{x | 0 ∈ T x}` is contained in the Kuratowski lower limit of `{x | ∃ v ∈ S n x, ‖v‖ ≤ δ n}`. -/
theorem TendstoGraphical.exists_tendsto_zero_subset_seqSetLiminf
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [SeminormedAddCommGroup Y]
    {S : ℕ → X → Set Y} {T : X → Set Y} (h : TendstoGraphical S T) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      {x | 0 ∈ T x} ⊆
        TopologicalSpace.seqSetLiminf (fun n ↦ {x | ∃ v ∈ S n x, ‖v‖ ≤ δ n}) := by
  let Z : Set X := {x | 0 ∈ T x}
  rcases Z.eq_empty_or_nonempty with hZ | hZne
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds, ?_⟩
    simpa only [Z, hZ] using empty_subset _
  · obtain ⟨xSeq, hxZ, hZ_cl⟩ := exists_seq_mem_subset_closure_range hZne
    have hex : ∀ j, ∃ p : ℕ → X × Y, Tendsto p atTop (𝓝 (xSeq j, (0 : Y))) ∧
        ∃ N : ℕ, ∀ n ≥ N, (p n).2 ∈ S n (p n).1 := fun j ↦ by
      have hj_gr : (xSeq j, (0 : Y)) ∈ setValuedGraph T := hxZ j
      obtain ⟨p, hp, hev⟩ :=
        TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.1 (h.2 hj_gr)
      exact ⟨p, hp, eventually_atTop.1 hev⟩
    choose p hp N hN using hex
    have hnorm : ∀ j, Tendsto (fun n ↦ ‖(p j n).2‖) atTop (𝓝 0) := fun j ↦
      tendsto_zero_iff_norm_tendsto_zero.1 ((continuous_snd.tendsto (xSeq j, (0 : Y))).comp (hp j))
    obtain ⟨δ, hδ_nn, hδ_lim, hδ_ev⟩ := exists_tendsto_zero_eventually_ge_and_le N hnorm
    refine ⟨δ, hδ_nn, hδ_lim, ?_⟩
    refine hZ_cl.trans (closure_minimal ?_ (TopologicalSpace.isClosed_seqSetLiminf _))
    rintro _ ⟨j, rfl⟩
    refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.2
      ⟨fun n ↦ (p j n).1, (continuous_fst.tendsto (xSeq j, (0 : Y))).comp (hp j), ?_⟩
    exact (hδ_ev j).mono fun n ⟨hnN, hn_le⟩ ↦ ⟨(p j n).2, hN j n hnN, hn_le⟩

/-- Full Painlevé–Kuratowski convergence of norm-tolerance approximate solution sets on a separable
pseudometric domain: if `S` converges graphically to `T`, there exist nonnegative tolerances
`δ n → 0` such that `{x | ∃ v ∈ S n x, ‖v‖ ≤ δ n}` Painlevé–Kuratowski converges to
`{x | 0 ∈ T x}`. -/
theorem TendstoGraphical.exists_tendsto_zero_tendstoPK
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [SeminormedAddCommGroup Y]
    {S : ℕ → X → Set Y} {T : X → Set Y} (h : TendstoGraphical S T) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      TopologicalSpace.TendstoPK (fun n ↦ {x | ∃ v ∈ S n x, ‖v‖ ≤ δ n}) {x | 0 ∈ T x} := by
  obtain ⟨δ, hδ_nn, hδ_lim, hsub⟩ := h.exists_tendsto_zero_subset_seqSetLiminf
  exact ⟨δ, hδ_nn, hδ_lim, h.seqSetLimsup_approxSolution_subset hδ_lim, hsub⟩

end NormedSolutionStability

section Witnesses

-- Positive non-constant witness on `ℝ → Set ℝ`: the shifted diagonal mappings
-- `S n x = {x - 1 / (n + 1)}` converge graphically to `T x = {x}`, with `{x | 0 ∈ T x} = {0}`.
example :
    ∃ (S : ℕ → ℝ → Set ℝ) (T : ℝ → Set ℝ),
      TendstoGraphical S T ∧ S 0 ≠ T ∧ {x | (0 : ℝ) ∈ T x} = {0} := by
  let S : ℕ → ℝ → Set ℝ := fun n x ↦ {x - 1 / ((n : ℝ) + 1)}
  let T : ℝ → Set ℝ := fun x ↦ {x}
  refine ⟨S, T, ?_, ?_, ?_⟩
  · rw [tendstoGraphical_iff, TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto]
    refine ⟨fun ⟨x, y⟩ φ q hφ hq hqS ↦ ?_, fun ⟨x, y⟩ hxy ↦ ?_⟩
    · have hq1 : Tendsto (fun k ↦ (q k).1) atTop (𝓝 x) := (continuous_fst.tendsto (x, y)).comp hq
      have hq2 : Tendsto (fun k ↦ (q k).2) atTop (𝓝 y) := (continuous_snd.tendsto (x, y)).comp hq
      have hq_eq : (fun k ↦ (q k).2) = fun k ↦ (q k).1 - 1 / ((φ k : ℝ) + 1) :=
        funext fun k ↦ mem_singleton_iff.1 (hqS k)
      have hlim : Tendsto (fun k ↦ (q k).2) atTop (𝓝 (x - 0)) :=
        hq_eq ▸ (hq1.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
      simpa only [T, mem_setValuedGraph_iff, mem_singleton_iff, sub_zero] using
        tendsto_nhds_unique hq2 hlim
    · simp only [T, mem_setValuedGraph_iff, mem_singleton_iff] at hxy
      rw [hxy]
      have hlim : Tendsto (fun n : ℕ ↦ (x, x - 1 / ((n : ℝ) + 1))) atTop (𝓝 (x, x)) :=
        tendsto_const_nhds.prodMk_nhds
          (by simpa only [sub_zero] using
            (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
      exact ⟨fun n ↦ (x, x - 1 / ((n : ℝ) + 1)), hlim,
        Eventually.of_forall fun n ↦ mem_singleton _⟩
  · intro heq
    have hmem : (0 : ℝ) ∈ S 0 0 := (congrFun heq 0).symm ▸ mem_singleton (0 : ℝ)
    simp only [S, mem_singleton_iff] at hmem; norm_num at hmem
  · ext x; simp [T, eq_comm]

-- Negative witness on `ℝ → Set ℝ`: the alternating constant correspondences `{0}` and `{1}` fail
-- to converge graphically to any correspondence, and the open-interval constant correspondence
-- fails to converge graphically to itself.
example :
    (∃ S : ℕ → ℝ → Set ℝ, ∀ T : ℝ → Set ℝ, ¬ TendstoGraphical S T) ∧
      ¬ TendstoGraphical (fun _ (_ : ℝ) ↦ Set.Ioo (0 : ℝ) 1) (fun _ ↦ Set.Ioo (0 : ℝ) 1) := by
  refine ⟨⟨fun n _ ↦ if Even n then {0} else {1}, fun T hT ↦ ?_⟩, fun hIoo ↦ ?_⟩
  · have h0T : (0, (0 : ℝ)) ∈ setValuedGraph T :=
      hT.1 (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2
        ⟨fun k ↦ 2 * k, fun _ ↦ (0, 0), fun _ _ hab ↦ by dsimp; omega, tendsto_const_nhds,
          fun k ↦ by have he : Even (2 * k) := ⟨k, by omega⟩; simp [he]⟩)
    obtain ⟨q, hq, hev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.1 (hT.2 h0T)
    have hq2 : Tendsto (fun n ↦ (q n).2) atTop (𝓝 (0 : ℝ)) :=
      (continuous_snd.tendsto (0, 0)).comp hq
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hq2.eventually (Iio_mem_nhds (one_pos (α := ℝ))))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hev
    let m := 2 * max N₁ N₂ + 1
    have ho : ¬ Even m := by simp [m]
    have hm2 := hN₂ m (by omega)
    simp only [mem_setValuedGraph_iff, ho, ↓reduceIte, mem_singleton_iff] at hm2
    have hm1 := hN₁ m (by omega); rw [hm2] at hm1; exact lt_irrefl 1 hm1
  · have hpre : IsClosed (Set.Ioo (0 : ℝ) 1) :=
      hIoo.isClosed_graph.preimage ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
    have heq : closure (Set.Ioo (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 := hpre.closure_eq
    rw [closure_Ioo zero_ne_one] at heq
    exact lt_irrefl 0 (heq ▸ left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Set.Ioo 0 1).1

end Witnesses

end VariationalAnalysis
