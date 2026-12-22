module

public import PaperLib.Order.Filter.OKPoint

/-!
# Milovich's Theorem, Weak $p$-Points, and Fubini Sum Obstructions

This module proves Milovich's Tukey-dominance and Tukey-top inclusion theorems for $\kappa$-OK and
$\mathfrak{c}$-OK ultrafilters without countable pseudo-intersections (and non-$p$-point
$\mathfrak{c}$-OK ultrafilters on $\mathbb{N}$), develops weak $p$-points on general types together
with their Stone–Čech remainder closure characterization, homeomorphism and Rudin–Keisler
invariance, Kunen's implication from $\aleph_1$-OK to weak $p$-points, and Fubini-sum exclusion over
countable index types, and deduces unconditional $\mathrm{ZFC}$ existence of non-$p$-point weak
$p$-points and mod-finite Tukey-top weak $p$-points on $\mathbb{N}$.

## Main declarations

- `Ultrafilter.IsKappaOK.tukeyGe_modFiniteInclusionPoset_of_not_hasCountablePseudointersections`,
  `Ultrafilter.IsKappaOK.tukeyGe_modFiniteInclusionPoset_of_not_isPPoint`,
  `Ultrafilter.IsContinuumOK.isModFiniteTukeyTop_of_not_hasCountablePseudointersections`,
  `Ultrafilter.IsContinuumOK.isTukeyTop_of_not_hasCountablePseudointersections`,
  `Ultrafilter.IsContinuumOK.isModFiniteTukeyTop_of_not_isPPoint`,
  `Ultrafilter.IsContinuumOK.isTukeyTop_of_not_isPPoint`: Milovich's theorem showing that
  $\mathfrak{c}$-OK ultrafilters without countable pseudo-intersections on countable types (and
  non-$p$-point $\mathfrak{c}$-OK ultrafilters on $\mathbb{N}$) are mod-finite Tukey-top under
  $\supseteq^*$ and Tukey-top under $\supseteq$.
- `Ultrafilter.IsWeakPPoint`, `Ultrafilter.isWeakPPoint_iff_not_mem_closure_remainder`,
  `Ultrafilter.isWeakPPoint_of_homeomorph_remainder`,
  `Ultrafilter.isWeakPPoint_iff_of_homeomorph_remainder`,
  `Ultrafilter.RudinKeislerEquiv.isWeakPPoint_iff`: weak $p$-points, their Stone–Čech remainder
  closure characterization, and topological and Rudin–Keisler invariance.
- `Ultrafilter.IsKappaOK.isWeakPPoint_of_aleph_one_le`, `Ultrafilter.IsContinuumOK.isWeakPPoint`,
  `Ultrafilter.not_isWeakPPoint_fubiniSum`, `Ultrafilter.not_isWeakPPoint_of_equiv_fubiniSum`,
  `Ultrafilter.not_isContinuumOK_fubiniSum`, `Ultrafilter.not_isContinuumOK_of_equiv_fubiniSum`:
  Kunen's weak $p$-point theorem and Fubini-sum obstructions.
- `Ultrafilter.exists_isWeakPPoint_and_not_isPPoint`, `Ultrafilter.exists_isWeakPPoint`,
  `Ultrafilter.exists_isContinuumOK_and_isWeakPPoint_and_isModFiniteTukeyTop`: unconditional
  $\mathrm{ZFC}$ existence corollaries.

## References

* S. Bardyla, *Combinatorics of Schur ultrafilters*, arXiv:2605.17411 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Cardinal Order PaperLib.Order Set Topology

namespace Ultrafilter

section MilovichTheorem

/-- **Milovich's Theorem** for general $\kappa$-OK ultrafilters: if $U$ is $\kappa$-OK on $\alpha$
and does not have countable pseudo-intersections, then
$(U, \supseteq^*) \ge_T [\kappa_{\mathrm{ord}}]^{<\omega}$. -/
theorem IsKappaOK.tukeyGe_modFiniteInclusionPoset_of_not_hasCountablePseudointersections
    {α : Type*} {U : Ultrafilter α} {κ : Cardinal} (hOK : U.IsKappaOK κ)
    (hnP : ¬ (U : Filter α).HasCountablePseudointersections) :
    TukeyGe (U : Filter α).ModFiniteInclusionPoset (Finset κ.ord.ToType) := by
  rw [Filter.hasCountablePseudointersections_iff] at hnP
  push Not at hnP
  rcases hnP with ⟨A, hAU, hno⟩
  obtain ⟨B, hBU, hB⟩ := (isKappaOK_iff.mp hOK).2 A hAU
  rw [Filter.tukeyGe_modFiniteInclusionPoset_finset_iff]
  refine ⟨B, hBU, fun S hSinf ⟨X, hXU, hXfin⟩ ↦ ?_⟩
  rcases hno X hXU with ⟨n, hn_inf⟩
  refine hn_inf ?_
  obtain ⟨F, hFS, hFcard⟩ := hSinf.exists_subset_card_eq (n + 1)
  have hdiff₁ : (X \ ⋂ i ∈ F, B i).Finite := by
    have hEq : X \ ⋂ i ∈ F, B i = ⋃ i ∈ F, (X \ B i) := by ext x; simp
    rw [hEq]
    exact F.finite_toSet.biUnion fun i hi ↦ hXfin i (hFS hi)
  have hdiff₂ : ((⋂ i ∈ F, B i) \ A n).Finite := hB F n (by omega)
  refine (hdiff₁.union hdiff₂).subset fun x ⟨hxX, hxnotA⟩ ↦ ?_
  by_cases hxB : x ∈ ⋂ i ∈ F, B i
  · exact Or.inr ⟨hxB, hxnotA⟩
  · exact Or.inl ⟨hxX, hxB⟩

/-- **Milovich's Theorem** on $\mathbb{N}$: if $U$ is $\kappa$-OK on $\mathbb{N}$ and not a
$p$-point, then $(U, \supseteq^*) \ge_T [\kappa_{\mathrm{ord}}]^{<\omega}$. -/
theorem IsKappaOK.tukeyGe_modFiniteInclusionPoset_of_not_isPPoint {U : Ultrafilter ℕ}
    {κ : Cardinal} (hOK : U.IsKappaOK κ) (hnP : ¬ U.IsPPoint) :
    TukeyGe (U : Filter ℕ).ModFiniteInclusionPoset (Finset κ.ord.ToType) := by
  rw [isPPoint_iff_isFree_and_hasCountablePseudointersections] at hnP
  exact hOK.tukeyGe_modFiniteInclusionPoset_of_not_hasCountablePseudointersections fun hp ↦
    hnP ⟨hOK.isFree, hp⟩

/-- Every $\mathfrak{c}$-OK ultrafilter without countable pseudo-intersections on a countable type
$\alpha$ is mod-finite Tukey-top under $\supseteq^*$. -/
theorem IsContinuumOK.isModFiniteTukeyTop_of_not_hasCountablePseudointersections
    {α : Type*} [Countable α] {U : Ultrafilter α} (hOK : U.IsContinuumOK)
    (hnP : ¬ (U : Filter α).HasCountablePseudointersections) :
    U.IsModFiniteTukeyTop := by
  have : Infinite α := hOK.isFree.infinite
  have hOK' : U.IsKappaOK (𝔠 : Cardinal.{0}) := isContinuumOK_iff.mp hOK
  have hge := hOK'.tukeyGe_modFiniteInclusionPoset_of_not_hasCountablePseudointersections hnP
  obtain ⟨f, hf⟩ := exists_injective_nat α
  have hcard : #(Set ℕ) = #(𝔠 : Cardinal.{0}).ord.ToType := by
    rw [Cardinal.mk_ord_toType]
    simp
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  have hinj : Function.Injective (fun s : Set α ↦ e (f '' s)) :=
    e.injective.comp (Set.image_injective.mpr hf)
  exact isModFiniteTukeyTop_iff_tukeyGe_finset_set.mpr
    (hge.trans (tukeyGe_finset_of_injective hinj))

/-- Every $\mathfrak{c}$-OK ultrafilter without countable pseudo-intersections on a countable type
$\alpha$ is Tukey-top under $\supseteq$. -/
theorem IsContinuumOK.isTukeyTop_of_not_hasCountablePseudointersections
    {α : Type*} [Countable α] {U : Ultrafilter α} (hOK : U.IsContinuumOK)
    (hnP : ¬ (U : Filter α).HasCountablePseudointersections) :
    U.IsTukeyTop := by
  have : Infinite α := hOK.isFree.infinite
  exact (hOK.isModFiniteTukeyTop_of_not_hasCountablePseudointersections hnP).isTukeyTop

/-- Every non-$p$-point $\mathfrak{c}$-OK ultrafilter on $\mathbb{N}$ is mod-finite Tukey-top under
$\supseteq^*$. -/
theorem IsContinuumOK.isModFiniteTukeyTop_of_not_isPPoint {U : Ultrafilter ℕ}
    (hOK : U.IsContinuumOK) (hnP : ¬ U.IsPPoint) :
    U.IsModFiniteTukeyTop := by
  rw [isPPoint_iff_isFree_and_hasCountablePseudointersections] at hnP
  exact hOK.isModFiniteTukeyTop_of_not_hasCountablePseudointersections fun hp ↦
    hnP ⟨hOK.isFree, hp⟩

/-- Every non-$p$-point $\mathfrak{c}$-OK ultrafilter on $\mathbb{N}$ is Tukey-top under
$\supseteq$. -/
theorem IsContinuumOK.isTukeyTop_of_not_isPPoint {U : Ultrafilter ℕ}
    (hOK : U.IsContinuumOK) (hnP : ¬ U.IsPPoint) :
    U.IsTukeyTop :=
  (hOK.isModFiniteTukeyTop_of_not_isPPoint hnP).isTukeyTop

end MilovichTheorem

section WeakPPoints

variable {α β : Type*}

/-- A free ultrafilter $U$ on a type $\alpha$ is a *weak $p$-point* if for every sequence
$V : \mathbb{N} \to \mathrm{Ultrafilter}\;\alpha$ of free ultrafilters distinct from $U$, there
exists a member $X \in U$ avoiding every $V(n)$ ($X \notin V(n)$ for all $n \in \mathbb{N}$). -/
def IsWeakPPoint (U : Ultrafilter α) : Prop :=
  U.IsFree ∧
    ∀ V : ℕ → Ultrafilter α,
      (∀ n : ℕ, (V n).IsFree ∧ V n ≠ U) →
        ∃ X ∈ U, ∀ n : ℕ, X ∉ V n

/-- Definitional equality characterizing `Ultrafilter.IsWeakPPoint`. -/
theorem isWeakPPoint_def (U : Ultrafilter α) :
    U.IsWeakPPoint =
      (U.IsFree ∧
        ∀ V : ℕ → Ultrafilter α,
          (∀ n : ℕ, (V n).IsFree ∧ V n ≠ U) →
            ∃ X ∈ U, ∀ n : ℕ, X ∉ V n) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.IsWeakPPoint` in terms of freeness and avoidance of
countable sequences of other free ultrafilters on $\alpha$. -/
@[simp, grind =]
theorem isWeakPPoint_iff {U : Ultrafilter α} :
    U.IsWeakPPoint ↔
      U.IsFree ∧
        ∀ V : ℕ → Ultrafilter α,
          (∀ n : ℕ, (V n).IsFree ∧ V n ≠ U) →
            ∃ X ∈ U, ∀ n : ℕ, X ∉ V n :=
  Iff.rfl

/-- Every weak $p$-point ultrafilter on $\alpha$ is free (`Ultrafilter.IsFree`). -/
lemma IsWeakPPoint.isFree {U : Ultrafilter α} (h : U.IsWeakPPoint) : U.IsFree :=
  h.1

/-- Every weak $p$-point ultrafilter on $\alpha$ refines `Filter.cofinite`. -/
lemma IsWeakPPoint.le_cofinite {U : Ultrafilter α} (h : U.IsWeakPPoint) :
    (U : Filter α) ≤ Filter.cofinite :=
  (isFree_iff U).mp h.1

/-- Topological Stone–Čech remainder characterization of weak $p$-points: a free ultrafilter
$p \in \beta\alpha \setminus \alpha$ (on the subtype of `Ultrafilter.IsFree` ultrafilters) is a weak
$p$-point if and only if $p$ does not belong to the subspace closure of any countable subset
$C \subseteq (\beta\alpha \setminus \alpha) \setminus \{p\}$. -/
theorem isWeakPPoint_iff_not_mem_closure_remainder
    (p : {W : Ultrafilter α // W.IsFree}) :
    p.val.IsWeakPPoint ↔
      ∀ C : Set {W : Ultrafilter α // W.IsFree},
        C.Countable → p ∉ C → p ∉ closure C := by
  refine ⟨fun ⟨_, hwp⟩ C hC hpC hp_cl ↦ ?_, fun hcl ↦ ⟨p.property, fun V hV ↦ ?_⟩⟩
  · rcases C.eq_empty_or_nonempty with rfl | hCne
    · simp at hp_cl
    · obtain ⟨f, rfl⟩ := hC.exists_eq_range hCne
      have hf : ∀ n : ℕ, ((f n).val).IsFree ∧ (f n).val ≠ p.val := fun n ↦
        ⟨(f n).property, fun hEq ↦ hpC ⟨n, Subtype.ext hEq⟩⟩
      obtain ⟨X, hXp, hnot⟩ := hwp (fun n ↦ (f n).val) hf
      have hopen : IsOpen {q : {W : Ultrafilter α // W.IsFree} | X ∈ q.val} :=
        isOpen_induced (ultrafilter_isOpen_basic X)
      obtain ⟨q, hqO, ⟨n, rfl⟩⟩ := mem_closure_iff.mp hp_cl _ hopen hXp
      exact hnot n hqO
  · let C : Set {W : Ultrafilter α // W.IsFree} := range fun n : ℕ ↦ ⟨V n, (hV n).1⟩
    have hpC : p ∉ C := by rintro ⟨n, hn⟩; exact (hV n).2 (congrArg Subtype.val hn)
    have hp_not_cl : p ∉ closure C := hcl C (countable_range _) hpC
    have hcompl_nhds : Cᶜ ∈ 𝓝 p :=
      Filter.mem_of_superset (isClosed_closure.compl_mem_nhds hp_not_cl)
        (compl_subset_compl.mpr subset_closure)
    rw [nhds_induced, Filter.mem_comap] at hcompl_nhds
    rcases hcompl_nhds with ⟨M, hMp, hMC⟩
    rcases (TopologicalSpace.IsTopologicalBasis.mem_nhds_iff ultrafilterBasis_is_basis).mp hMp
      with ⟨_, ⟨X, rfl⟩, hXp, hXM⟩
    exact ⟨X, hXp, fun n hXVn ↦
      (hMC (hXM hXVn) : (⟨V n, (hV n).1⟩ : {W : Ultrafilter α // W.IsFree}) ∈ Cᶜ) ⟨n, rfl⟩⟩

/-- Topological homeomorphism invariance of weak $p$-points on Stone–Čech remainders: any
homeomorphism $h : (\beta\alpha \setminus \alpha) \simeq_t (\beta\beta \setminus \beta)$ between
free-ultrafilter remainders sends weak $p$-points to weak $p$-points. -/
theorem isWeakPPoint_of_homeomorph_remainder
    (h : {W : Ultrafilter α // W.IsFree} ≃ₜ {W : Ultrafilter β // W.IsFree})
    (p : {W : Ultrafilter α // W.IsFree}) (hp : p.val.IsWeakPPoint) :
    (h p).val.IsWeakPPoint := by
  rw [isWeakPPoint_iff_not_mem_closure_remainder] at hp ⊢
  intro C hC hpC hp_cl
  have hp_notMem : p ∉ h.symm '' C := by
    rintro ⟨q, hqC, hEq⟩
    exact hpC (by simpa [← hEq] using hqC)
  refine hp (h.symm '' C) (hC.image h.symm) hp_notMem ?_
  rw [← h.symm.image_closure]
  exact ⟨h p, hp_cl, h.symm_apply_apply p⟩

/-- Two-way topological homeomorphism invariance of `Ultrafilter.IsWeakPPoint` between Stone–Čech
remainders of free ultrafilters. -/
theorem isWeakPPoint_iff_of_homeomorph_remainder
    (h : {W : Ultrafilter α // W.IsFree} ≃ₜ {W : Ultrafilter β // W.IsFree})
    (p : {W : Ultrafilter α // W.IsFree}) :
    (h p).val.IsWeakPPoint ↔ p.val.IsWeakPPoint :=
  ⟨fun hhp ↦ (h.symm_apply_apply p) ▸ isWeakPPoint_of_homeomorph_remainder h.symm (h p) hhp,
    isWeakPPoint_of_homeomorph_remainder h p⟩

private lemma exists_mem_notMem_of_ne {U V : Ultrafilter α} (hne : V ≠ U) :
    ∃ A ∈ U, A ∉ V := by
  by_contra! hall
  apply hne
  ext S
  rcases U.mem_or_compl_mem S with hSU | hScU
  · exact ⟨fun _ ↦ hSU, fun h ↦ hall S h⟩
  · refine ⟨fun hSV ↦ (V.empty_notMem ?_).elim, fun hSU ↦ (U.empty_notMem ?_).elim⟩
    · simpa using Filter.inter_mem hSV (hall Sᶜ hScU)
    · simpa using Filter.inter_mem hSU hScU

/-- Every free ultrafilter on $\alpha$ having countable pseudo-intersections is a weak $p$-point. -/
theorem IsFree.isWeakPPoint_of_hasCountablePseudointersections {U : Ultrafilter α}
    (hU : U.IsFree) (hp : (U : Filter α).HasCountablePseudointersections) :
    U.IsWeakPPoint := by
  refine ⟨hU, fun V hV ↦ ?_⟩
  choose A hAU hAV using fun n ↦ exists_mem_notMem_of_ne (hV n).2
  obtain ⟨X, hXU, hfin⟩ := Filter.hasCountablePseudointersections_iff.mp hp A hAU
  refine ⟨X, hXU, fun n hXV ↦ hAV n ?_⟩
  have hcompl : (X \ A n)ᶜ ∈ V n :=
    ((isFree_iff (V n)).mp (hV n).1) (Filter.mem_cofinite.mpr (by simpa using hfin n))
  refine Filter.mem_of_superset (Filter.inter_mem hXV hcompl) fun x ⟨hxX, hxnot⟩ ↦ ?_
  by_contra hxA
  exact hxnot ⟨hxX, hxA⟩

/-- Every $p$-point ultrafilter on $\mathbb{N}$ is a weak $p$-point. -/
theorem IsPPoint.isWeakPPoint {U : Ultrafilter ℕ} (hU : U.IsPPoint) : U.IsWeakPPoint :=
  hU.isFree.isWeakPPoint_of_hasCountablePseudointersections hU.hasCountablePseudointersections

/-- Under the Continuum Hypothesis $\mathfrak{c} = \aleph_1$, there exists a weak $p$-point on
$\mathbb{N}$ via $p$-points. -/
theorem exists_isWeakPPoint_of_continuum_eq_aleph_one
    (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, U.IsWeakPPoint := by
  obtain ⟨U, hU⟩ := exists_isPPoint_of_continuum_eq_aleph_one hCH
  exact ⟨U, hU.isWeakPPoint⟩

/-- For any $a \in \alpha$, the principal ultrafilter `pure a` is not a weak $p$-point. -/
theorem not_isWeakPPoint_pure (a : α) : ¬ (pure a : Ultrafilter α).IsWeakPPoint :=
  fun h ↦ not_isFree_pure a h.isFree

/-- **Kunen's Weak $p$-Point Theorem**: every $\kappa$-OK ultrafilter on $\alpha$ with
$\aleph_1 \le \kappa$ is a weak $p$-point. -/
theorem IsKappaOK.isWeakPPoint_of_aleph_one_le {U : Ultrafilter α} {κ : Cardinal}
    (hκ : ℵ₁ ≤ κ) (hOK : U.IsKappaOK κ) :
    U.IsWeakPPoint := by
  have hOK₁ : U.IsKappaOK ℵ₁ := hOK.mono_card hκ
  refine ⟨hOK₁.isFree, fun V hV ↦ ?_⟩
  choose A hAU hAV using fun n ↦ exists_mem_notMem_of_ne (hV n).2
  let Ω₁ := (ℵ₁ : Cardinal).ord.ToType
  obtain ⟨B, hBU, hB⟩ := (isKappaOK_iff.mp hOK₁).2 A hAU
  let J : ℕ → Set Ω₁ := fun n ↦ {i : Ω₁ | B i ∈ V n}
  have hJ_fin : ∀ n : ℕ, (J n).Finite := fun n ↦ by
    by_contra hinf
    have hinf' : (J n).Infinite := hinf
    obtain ⟨F, hFJ, hFcard⟩ := hinf'.exists_subset_card_eq (n + 1)
    have hinter_V : (⋂ i ∈ F, B i) ∈ V n :=
      (Filter.biInter_finset_mem F).mpr fun i hi ↦ hFJ hi
    have hdiff_fin : ((⋂ i ∈ F, B i) \ A n).Finite := hB F n (by omega)
    have hcompl_V : ((⋂ i ∈ F, B i) \ A n)ᶜ ∈ V n :=
      ((isFree_iff (V n)).mp (hV n).1) (Filter.mem_cofinite.mpr (by simpa using hdiff_fin))
    refine hAV n (Filter.mem_of_superset (Filter.inter_mem hinter_V hcompl_V)
      fun x ⟨hxB, hxnot⟩ ↦ ?_)
    by_contra hxA
    exact hxnot ⟨hxB, hxA⟩
  have hUnion_cnt : (⋃ n : ℕ, J n).Countable := countable_iUnion fun n ↦ (hJ_fin n).countable
  have hnot_univ : (⋃ n : ℕ, J n) ≠ Set.univ := fun hEq ↦ by
    have : Countable Ω₁ := countable_univ_iff.mp (hEq ▸ hUnion_cnt)
    have hle : #Ω₁ ≤ ℵ₀ := Cardinal.mk_le_aleph0
    rw [Cardinal.mk_ord_toType] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one
  obtain ⟨i₀, hi₀⟩ := nonempty_compl.mpr hnot_univ
  exact ⟨B i₀, hBU i₀, fun n hBV ↦ hi₀ (mem_iUnion.mpr ⟨n, hBV⟩)⟩

/-- Equivalent strict-inequality formulation of Kunen's weak $p$-point theorem: every $\kappa$-OK
ultrafilter on $\alpha$ with $\aleph_0 < \kappa$ is a weak $p$-point. -/
theorem IsKappaOK.isWeakPPoint_of_aleph0_lt {U : Ultrafilter α} {κ : Cardinal}
    (hκ : ℵ₀ < κ) (hOK : U.IsKappaOK κ) :
    U.IsWeakPPoint :=
  hOK.isWeakPPoint_of_aleph_one_le (Cardinal.aleph_one_le_iff.mpr hκ)

/-- Every $\mathfrak{c}$-OK ultrafilter on $\alpha$ is a weak $p$-point. -/
theorem IsContinuumOK.isWeakPPoint {U : Ultrafilter α} (hOK : U.IsContinuumOK) :
    U.IsWeakPPoint :=
  (isContinuumOK_iff.mp hOK).isWeakPPoint_of_aleph_one_le Cardinal.aleph_one_le_continuum

private lemma RudinKeislerEquiv.isWeakPPoint_of_symm {U : Ultrafilter α} {W : Ultrafilter β}
    (hAB : U.RudinKeislerEquiv W) (hW : W.IsWeakPPoint) :
    U.IsWeakPPoint := by
  classical
  rcases rudinKeislerEquiv_iff.mp hAB with ⟨f, Y₀, hY₀W, hinj, hmap⟩
  have hU_free : U.IsFree :=
    (isFree_iff U).mpr (hAB.rudinKeislerLe_symm.le_cofinite hW.le_cofinite)
  refine ⟨hU_free, fun V hV ↦ ?_⟩
  let X₀ : Set α := f '' Y₀
  have hX₀U : X₀ ∈ U := by
    rw [← hmap, Ultrafilter.mem_map]
    exact Filter.mem_of_superset hY₀W (subset_preimage_image f Y₀)
  by_cases hex : ∃ n : ℕ, X₀ ∈ V n
  · obtain ⟨n₀, hn₀⟩ := hex
    obtain ⟨y_def, _⟩ := Filter.nonempty_of_mem hY₀W
    let e := hinj.bijOn_image.equiv
    let g : α → β := fun x ↦ if hx : x ∈ X₀ then (e.symm ⟨x, hx⟩ : β) else y_def
    have hg_fg : ∀ y ∈ Y₀, g (f y) = y := fun y hy ↦ by
      have hfx : f y ∈ X₀ := ⟨y, hy, rfl⟩
      have hEq : (⟨f y, hfx⟩ : X₀) = e ⟨y, hy⟩ := Subtype.ext rfl
      simp [g, hfx, hEq]
    have hfg_id : ∀ x ∈ X₀, f (g x) = x := fun x hx ↦ by
      simp only [g, dite_eq_left hx]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hg_injOn : InjOn g X₀ := fun x₁ hx₁ x₂ hx₂ hEq ↦ by
      rw [← hfg_id x₁ hx₁, ← hfg_id x₂ hx₂, hEq]
    have map_free_ne : ∀ m : ℕ, X₀ ∈ V m →
        (Ultrafilter.map g (V m)).IsFree ∧ Ultrafilter.map g (V m) ≠ W := fun m hm ↦ by
      refine ⟨(isFree_iff_compl_mem_of_finite _).mpr fun F hF ↦ ?_, fun hEq ↦ (hV m).2 ?_⟩
      · rw [Ultrafilter.mem_map]
        have hfin_img : (g '' (X₀ ∩ g ⁻¹' F)).Finite :=
          hF.subset (image_subset_iff.mpr inter_subset_right)
        have hfin_pre : (X₀ ∩ g ⁻¹' F).Finite :=
          Set.Finite.of_finite_image hfin_img (hg_injOn.mono inter_subset_left)
        have hcompl : (X₀ ∩ g ⁻¹' F)ᶜ ∈ V m :=
          (isFree_iff_compl_mem_of_finite (V m)).mp (hV m).1 _ hfin_pre
        exact Filter.mem_of_superset (Filter.inter_mem hm hcompl) fun x ⟨hxX, hxnot⟩ hxF ↦
          hxnot ⟨hxX, hxF⟩
      · rw [← hmap, ← hEq]
        ext s
        rw [Ultrafilter.mem_map, Ultrafilter.mem_map]
        refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
        · filter_upwards [hm, hs] with x hxX hxs
          rwa [Set.mem_preimage, Set.mem_preimage, hfg_id x hxX]
        · filter_upwards [hm, hs] with x hxX hxs
          rwa [Set.mem_preimage, Set.mem_preimage, hfg_id x hxX] at hxs
    let V' : ℕ → Ultrafilter β := fun n ↦
      if X₀ ∈ V n then Ultrafilter.map g (V n) else Ultrafilter.map g (V n₀)
    have hV' : ∀ n : ℕ, (V' n).IsFree ∧ V' n ≠ W := fun n ↦ by
      dsimp only [V']
      split_ifs with hn
      · exact map_free_ne n hn
      · exact map_free_ne n₀ hn₀
    obtain ⟨Y, hYW, hnot⟩ := hW.2 V' hV'
    have hfY : f '' (Y ∩ Y₀) ∈ U := by
      rw [← hmap, Ultrafilter.mem_map]
      exact Filter.mem_of_superset (Filter.inter_mem hYW hY₀W) (subset_preimage_image f _)
    refine ⟨f '' (Y ∩ Y₀), hfY, fun n hmem ↦ ?_⟩
    by_cases hn : X₀ ∈ V n
    · have hVn' : V' n = Ultrafilter.map g (V n) := ite_eq_left hn
      refine hnot n ?_
      rw [hVn', Ultrafilter.mem_map]
      refine Filter.mem_of_superset hmem ?_
      rintro _ ⟨y, ⟨hyY, hyY₀⟩, rfl⟩
      simpa [hg_fg y hyY₀] using hyY
    · exact hn (Filter.mem_of_superset hmem (image_mono inter_subset_right))
  · push Not at hex
    exact ⟨X₀, hX₀U, hex⟩

/-- Rudin–Keisler equivalence invariance of `Ultrafilter.IsWeakPPoint` between arbitrary types. -/
theorem RudinKeislerEquiv.isWeakPPoint_iff {U : Ultrafilter α} {W : Ultrafilter β}
    (h : U.RudinKeislerEquiv W) :
    U.IsWeakPPoint ↔ W.IsWeakPPoint :=
  ⟨fun hU ↦ h.symm.isWeakPPoint_of_symm hU, fun hW ↦ h.isWeakPPoint_of_symm hW⟩

/-- Bijection pushforward invariance of `Ultrafilter.IsWeakPPoint`. -/
theorem isWeakPPoint_map_equiv_iff (e : α ≃ β) {U : Ultrafilter α} :
    (Ultrafilter.map e U).IsWeakPPoint ↔ U.IsWeakPPoint :=
  (RudinKeislerEquiv.of_equiv e U).isWeakPPoint_iff

/-- For any countable index type $I$, free ultrafilter $U$ on $I$, and family $V$ of free
ultrafilters on $\beta$, the Cartesian Fubini sum `Ultrafilter.fubiniSum` $U\;V$ on $I \times \beta$
is not a weak $p$-point. -/
theorem not_isWeakPPoint_fubiniSum {I : Type*} [Countable I] {U : Ultrafilter I}
    {V : I → Ultrafilter β} (hU : U.IsFree) (hV : ∀ i : I, (V i).IsFree) :
    ¬ (U.fubiniSum V).IsWeakPPoint := by
  intro ⟨_, hwp⟩
  have : Infinite I := hU.infinite
  obtain ⟨g, hg⟩ := exists_surjective_nat I
  let V' : ℕ → Ultrafilter (I × β) := fun n ↦ Ultrafilter.map (Prod.mk (g n)) (V (g n))
  have hV'_free : ∀ n : ℕ, (V' n).IsFree := fun n ↦ by
    rw [isFree_iff]
    intro s hs
    rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact ((isFree_iff (V (g n))).mp (hV (g n))) (Filter.mem_cofinite.mpr
      ((Filter.mem_cofinite.mp hs).preimage (Prod.mk_right_injective (g n)).injOn))
  have hV'_ne : ∀ n : ℕ, V' n ≠ U.fubiniSum V := fun n hEq ↦ by
    let S : Set (I × β) := {g n} ×ˢ Set.univ
    have hS_V' : S ∈ V' n :=
      Ultrafilter.mem_map.mpr (Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ ⟨rfl, trivial⟩)
    have hSc_sum : Sᶜ ∈ U.fubiniSum V := by
      rw [mem_fubiniSum_iff]
      have hne_U : ({g n}ᶜ : Set I) ∈ U :=
        (isFree_iff_compl_mem_of_finite U).mp hU {g n} (finite_singleton (g n))
      refine Filter.mem_of_superset hne_U fun m (hmn : m ≠ g n) ↦ ?_
      exact Filter.mem_of_superset Filter.univ_mem fun _ _ ⟨heq, _⟩ ↦ hmn heq
    exact (U.fubiniSum V).empty_notMem
      (Set.inter_compl_self S ▸ Filter.inter_mem (f := (U.fubiniSum V : Filter (I × β)))
        (hEq ▸ hS_V') hSc_sum)
  obtain ⟨X, hXsum, hnot⟩ := hwp V' (fun n ↦ ⟨hV'_free n, hV'_ne n⟩)
  obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem (mem_fubiniSum_iff.mp hXsum)
  obtain ⟨n₀, rfl⟩ := hg i₀
  exact hnot n₀ (Ultrafilter.mem_map.mpr hi₀)

/-- No ultrafilter $W$ Rudin–Keisler equivalent to a Fubini sum $\sum_{i \in U} V_i$ of free
ultrafilters over a free ultrafilter $U$ on a countable type $I$ is a weak $p$-point. -/
theorem not_isWeakPPoint_of_equiv_fubiniSum {I : Type*} [Countable I] {U : Ultrafilter I}
    {W : Ultrafilter α} {V : I → Ultrafilter β} (hU : U.IsFree) (hV : ∀ i : I, (V i).IsFree)
    (hW : W.RudinKeislerEquiv (U.fubiniSum V)) :
    ¬ W.IsWeakPPoint :=
  fun hWP ↦ not_isWeakPPoint_fubiniSum hU hV (hW.isWeakPPoint_iff.mp hWP)

/-- For any countable index type $I$, free ultrafilter $U$ on $I$, and family $V$ of free
ultrafilters on $\beta$, the Fubini sum `Ultrafilter.fubiniSum` $U\;V$ is not $\kappa$-OK for
$\aleph_1 \le \kappa$. -/
theorem not_isKappaOK_fubiniSum {I : Type*} [Countable I] {U : Ultrafilter I}
    {V : I → Ultrafilter β} {κ : Cardinal} (hκ : ℵ₁ ≤ κ)
    (hU : U.IsFree) (hV : ∀ i : I, (V i).IsFree) :
    ¬ (U.fubiniSum V).IsKappaOK κ :=
  fun hOK ↦ not_isWeakPPoint_fubiniSum hU hV (hOK.isWeakPPoint_of_aleph_one_le hκ)

/-- No ultrafilter $W$ Rudin–Keisler equivalent to a Fubini sum $\sum_{i \in U} V_i$ of free
ultrafilters over a free ultrafilter $U$ on a countable type $I$ is $\kappa$-OK for
$\aleph_1 \le \kappa$. -/
theorem not_isKappaOK_of_equiv_fubiniSum {I : Type*} [Countable I] {U : Ultrafilter I}
    {W : Ultrafilter α} {V : I → Ultrafilter β} {κ : Cardinal} (hκ : ℵ₁ ≤ κ)
    (hU : U.IsFree) (hV : ∀ i : I, (V i).IsFree)
    (hW : W.RudinKeislerEquiv (U.fubiniSum V)) :
    ¬ W.IsKappaOK κ :=
  fun hOK ↦ not_isWeakPPoint_of_equiv_fubiniSum hU hV hW (hOK.isWeakPPoint_of_aleph_one_le hκ)

/-- For any countable index type $I$, free ultrafilter $U$ on $I$, and family $V$ of free
ultrafilters on $\beta$, the Fubini sum `Ultrafilter.fubiniSum` $U\;V$ is not $\mathfrak{c}$-OK. -/
theorem not_isContinuumOK_fubiniSum {I : Type*} [Countable I] {U : Ultrafilter I}
    {V : I → Ultrafilter β} (hU : U.IsFree) (hV : ∀ i : I, (V i).IsFree) :
    ¬ (U.fubiniSum V).IsContinuumOK :=
  fun hOK ↦ not_isWeakPPoint_fubiniSum hU hV hOK.isWeakPPoint

/-- No ultrafilter $W$ Rudin–Keisler equivalent to a Fubini sum $\sum_{i \in U} V_i$ of free
ultrafilters over a free ultrafilter $U$ on a countable type $I$ is $\mathfrak{c}$-OK. -/
theorem not_isContinuumOK_of_equiv_fubiniSum {I : Type*} [Countable I] {U : Ultrafilter I}
    {W : Ultrafilter α} {V : I → Ultrafilter β} (hU : U.IsFree) (hV : ∀ i : I, (V i).IsFree)
    (hW : W.RudinKeislerEquiv (U.fubiniSum V)) :
    ¬ W.IsContinuumOK :=
  fun hOK ↦ not_isWeakPPoint_of_equiv_fubiniSum hU hV hW hOK.isWeakPPoint

/-- Unconditional $\mathrm{ZFC}$ separation of $\aleph_0$-OK from weak $p$-points: there exists a
free ($\aleph_0$-OK) ultrafilter on $\mathbb{N}$ that is not a weak $p$-point. -/
theorem exists_isKappaOK_aleph0_and_not_isWeakPPoint :
    ∃ W : Ultrafilter ℕ, W.IsKappaOK (ℵ₀ : Cardinal.{0}) ∧ ¬ W.IsWeakPPoint := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : U.IsFree := isFree_hyperfilter ℕ
  let W : Ultrafilter ℕ := Ultrafilter.map Nat.pairEquiv (U.fubiniProd U)
  have hW_free : W.IsFree :=
    (isFree_iff W).mpr ((RudinKeislerEquiv.of_equiv Nat.pairEquiv (U.fubiniProd U))
      |>.rudinKeislerLe_symm.le_cofinite (fubiniProd_le_cofinite_left ((isFree_iff U).mp hU)))
  exact ⟨W, hW_free.isKappaOK_aleph0,
    not_isWeakPPoint_of_equiv_fubiniSum hU (fun _ ↦ hU)
      (RudinKeislerEquiv.of_equiv Nat.pairEquiv (U.fubiniProd U))⟩

/-- Unconditional $\mathrm{ZFC}$ existence of a weak $p$-point ultrafilter on $\mathbb{N}$ that is
not a $p$-point. -/
theorem exists_isWeakPPoint_and_not_isPPoint :
    ∃ U : Ultrafilter ℕ, U.IsWeakPPoint ∧ ¬ U.IsPPoint :=
  let ⟨U, hOK, hnP⟩ := exists_isContinuumOK_and_not_isPPoint
  ⟨U, hOK.isWeakPPoint, hnP⟩

/-- Unconditional $\mathrm{ZFC}$ existence of a weak $p$-point ultrafilter on $\mathbb{N}$. -/
theorem exists_isWeakPPoint : ∃ U : Ultrafilter ℕ, U.IsWeakPPoint :=
  let ⟨U, hWP, _⟩ := exists_isWeakPPoint_and_not_isPPoint
  ⟨U, hWP⟩

/-- Unconditional $\mathrm{ZFC}$ existence of an ultrafilter on $\mathbb{N}$ that is simultaneously
$\mathfrak{c}$-OK, a weak $p$-point, not a $p$-point, mod-finite Tukey-top under $\supseteq^*$, and
Tukey-top under $\supseteq$. -/
theorem exists_isContinuumOK_and_isWeakPPoint_and_isModFiniteTukeyTop :
    ∃ U : Ultrafilter ℕ,
      U.IsContinuumOK ∧ U.IsWeakPPoint ∧ ¬ U.IsPPoint ∧
        U.IsModFiniteTukeyTop ∧ U.IsTukeyTop := by
  obtain ⟨U, hOK, hnP⟩ := exists_isContinuumOK_and_not_isPPoint
  have hMod : U.IsModFiniteTukeyTop := hOK.isModFiniteTukeyTop_of_not_isPPoint hnP
  exact ⟨U, hOK, hOK.isWeakPPoint, hnP, hMod, hMod.isTukeyTop⟩

/-- Positive non-vacuity witness on a nontrivial carrier: `Ultrafilter.IsWeakPPoint` holds for an
ultrafilter on $\mathbb{N}$. -/
theorem exists_isWeakPPoint_nontrivial :
    ∃ (α : Type) (U : Ultrafilter α), Nontrivial α ∧ U.IsWeakPPoint :=
  let ⟨U, hU⟩ := exists_isWeakPPoint
  ⟨ℕ, U, inferInstance, hU⟩

/-- Negative non-tautology witness on a nontrivial carrier: there exists a free ultrafilter on
$\mathbb{N}$ for which `Ultrafilter.IsWeakPPoint` fails. -/
theorem exists_not_isWeakPPoint_nontrivial :
    ∃ (α : Type) (U : Ultrafilter α), Nontrivial α ∧ U.IsFree ∧ ¬ U.IsWeakPPoint :=
  let ⟨W, hOK, hnWP⟩ := exists_isKappaOK_aleph0_and_not_isWeakPPoint
  ⟨ℕ, W, inferInstance, hOK.isFree, hnWP⟩

end WeakPPoints

end Ultrafilter
