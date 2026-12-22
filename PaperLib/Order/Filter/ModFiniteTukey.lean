module

public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.Order.Filter.FubiniSum
public import PaperLib.Order.Filter.TukeyTop
public import PaperLib.Order.Filter.Tukey.CountablyDirected
public import Mathlib.Topology.Compactification.StoneCech

/-!
# Countable Pseudo-Intersections, Mod-Finite Tukey-Topness, and Stone–Čech Invariance

This module develops countable pseudo-intersections on filters and ultrafilters, their equivalence
with countable directedness (`PaperLib.Order.IsCountablyDirected`) of $(F, \supseteq^*)$, strict
Tukey separation $(F, \supseteq^*) <_T (F, \supseteq)$ for proper filters refining `Filter.cofinite`
on $\mathbb{N}$, mod-finite Tukey-top filters and ultrafilters (`Filter.IsModFiniteTukeyTop`,
`Ultrafilter.IsModFiniteTukeyTop`), Fubini-sum lifting of Tukey dominance over $[I]^{<\omega}$ via
`Ultrafilter.fubiniSum` and unconditional $\mathrm{ZFC}$ existence of free mod-finite Tukey-top
ultrafilters, Milovich's dichotomy and reformulation on $\mathbb{N}$, and topological homeomorphism
invariance on $\beta\alpha$ and the Stone–Čech remainder $\beta\alpha \setminus \alpha$.

## Main declarations

- `Filter.HasCountablePseudointersections`,
  `Filter.hasCountablePseudointersections_iff_isCountablyDirected`,
  `Filter.HasCountablePseudointersections.tukeyLt_of_le_cofinite`,
  `Ultrafilter.tukeyLt_modFinite_revInclusion_of_hasCountablePseudointersections`: countable
  pseudo-intersections, equivalence with countable directedness of $(F, \supseteq^*)$, and strict
  Tukey separation $(F, \supseteq^*) <_T (F, \supseteq)$ on $\mathbb{N}$.
- `Filter.IsModFiniteTukeyTop`, `Ultrafilter.IsModFiniteTukeyTop`,
  `Ultrafilter.tukeyGe_modFinite_fubiniSum_of_tukeyGe_revInclusion`,
  `Ultrafilter.exists_le_cofinite_and_isModFiniteTukeyTop`,
  `Ultrafilter.exists_isFree_and_isModFiniteTukeyTop`, `Ultrafilter.isModFiniteTukeyTop_tfae`:
  mod-finite Tukey-top filters and ultrafilters, Fubini-sum lifting, and unconditional
  $\mathrm{ZFC}$ existence on every infinite type.
- `Ultrafilter.hasCountablePseudointersections_or_exists_tukeyGe_revInclusion`,
  `Ultrafilter.forall_isModFiniteTukeyTop_iff_forall_isTukeyTop_and_not_pPoint`,
  `Ultrafilter.forall_isFree_isModFiniteTukeyTop_iff`: Milovich's dichotomy and characterization of
  universal mod-finite Tukey-topness among free ultrafilters on $\mathbb{N}$.
- `Order.tukeyEquiv_nhds_of_homeomorph`, `Ultrafilter.tukeyEquiv_nhds_revInclusionPoset`,
  `Ultrafilter.isTukeyTop_of_homeomorph_ultrafilter`,
  `Ultrafilter.tukeyEquiv_nhds_subtype_isFree_modFiniteInclusionPoset`,
  `Ultrafilter.isModFiniteTukeyTop_of_homeomorph_remainder`: neighborhood Tukey equivalences and
  topological homeomorphism invariance on $\beta\alpha$ and $\beta\alpha \setminus \alpha$.
-/

@[expose] public section

section CountablePseudointersections

open Cardinal Order PaperLib.Order

/-- A filter $F$ on $\alpha$ *has countable pseudo-intersections* if for every sequence
$S : \mathbb{N} \to \mathcal{P}(\alpha)$ of members of $F$, there exists $B \in F$ such that
$B \setminus S(n)$ is finite for every $n \in \mathbb{N}$. -/
def Filter.HasCountablePseudointersections {α : Type*} (F : Filter α) : Prop :=
  ∀ S : ℕ → Set α, (∀ n : ℕ, S n ∈ F) → ∃ B ∈ F, ∀ n : ℕ, (B \ S n).Finite

/-- Definitional unfolding of `Filter.HasCountablePseudointersections`. -/
lemma Filter.hasCountablePseudointersections_def {α : Type*} (F : Filter α) :
    F.HasCountablePseudointersections =
      ∀ S : ℕ → Set α, (∀ n : ℕ, S n ∈ F) → ∃ B ∈ F, ∀ n : ℕ, (B \ S n).Finite :=
  rfl

/-- Logical equivalence unfolding `Filter.HasCountablePseudointersections`. -/
@[simp, grind =]
lemma Filter.hasCountablePseudointersections_iff {α : Type*} {F : Filter α} :
    F.HasCountablePseudointersections ↔
      ∀ S : ℕ → Set α, (∀ n : ℕ, S n ∈ F) → ∃ B ∈ F, ∀ n : ℕ, (B \ S n).Finite :=
  Iff.rfl

/-- A filter $F$ on $\alpha$ has countable pseudo-intersections if and only if the mod-finite
reverse inclusion preorder `Filter.ModFiniteInclusionPoset` $(F, \supseteq^*)$ is countably
directed (`PaperLib.Order.IsCountablyDirected`). -/
theorem Filter.hasCountablePseudointersections_iff_isCountablyDirected {α : Type*} {F : Filter α} :
    F.HasCountablePseudointersections ↔ IsCountablyDirected F.ModFiniteInclusionPoset := by
  rw [Filter.hasCountablePseudointersections_iff, isCountablyDirected_iff]
  refine ⟨fun hp A hA ↦ ?_, fun hcd S hSF ↦ ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨default, by simp⟩
    · rcases hA.exists_eq_range hne with ⟨f, rfl⟩
      rcases hp (fun n ↦ (f n).elem.val) (fun n ↦ (f n).elem.property) with ⟨B, hBF, hB⟩
      refine ⟨ModFiniteInclusionPoset.ofMem B hBF, ?_⟩
      rintro _ ⟨n, rfl⟩
      simpa using hB n
  · let A : Set F.ModFiniteInclusionPoset :=
      Set.range fun n : ℕ ↦ ModFiniteInclusionPoset.ofMem (S n) (hSF n)
    rcases hcd A (Set.countable_range _) with ⟨u, hu⟩
    exact ⟨u.elem.val, u.elem.property, fun n ↦ by simpa using hu _ (Set.mem_range_self n)⟩

/-- If $F$ has countable pseudo-intersections, then $(F, \supseteq^*)$ does not Tukey dominate
$\mathbb{N}$. -/
theorem Filter.HasCountablePseudointersections.not_tukeyGe_nat {α : Type*} {F : Filter α}
    (hF : F.HasCountablePseudointersections) :
    ¬ TukeyGe F.ModFiniteInclusionPoset ℕ :=
  isCountablyDirected_iff_not_tukeyGe_nat.mp
    (Filter.hasCountablePseudointersections_iff_isCountablyDirected.mp hF)

/-- If $F$ has countable pseudo-intersections, then $(F, \supseteq^*)$ does not Tukey dominate
`Finset I` ($[I]^{<\omega}$) for any infinite index type $I$. -/
theorem Filter.HasCountablePseudointersections.not_tukeyGe_finset_of_infinite {α I : Type*}
    [Infinite I] {F : Filter α} (hF : F.HasCountablePseudointersections) :
    ¬ TukeyGe F.ModFiniteInclusionPoset (Finset I) := by
  intro htuk
  have h1 : TukeyGe (Finset I) (Finset ℕ) :=
    tukeyGe_finset_of_embedding (Infinite.natEmbedding I)
  have h2 : TukeyGe (Finset ℕ) ℕ := (tukeyEquiv_iff_tukeyGe.mp tukeyEquiv_finset_nat_nat).1
  exact hF.not_tukeyGe_nat ((htuk.trans h1).trans h2)

/-- Specialization to $[\omega_1]^{<\omega}$: if $F$ has countable pseudo-intersections, then
$(F, \supseteq^*)$ does not Tukey dominate `Finset (ℵ₁ : Cardinal.{0}).ord.ToType`. -/
theorem Filter.HasCountablePseudointersections.not_tukeyGe_finset_aleph1 {α : Type*}
    {F : Filter α} (hF : F.HasCountablePseudointersections) :
    ¬ TukeyGe F.ModFiniteInclusionPoset (Finset (ℵ₁ : Cardinal.{0}).ord.ToType) := by
  have : Infinite (ℵ₁ : Cardinal.{0}).ord.ToType :=
    Cardinal.infinite_iff.mpr (by
      rw [Cardinal.mk_ord_toType]
      exact le_of_lt Cardinal.aleph0_lt_aleph_one)
  exact hF.not_tukeyGe_finset_of_infinite

/-- Specialization to $[\mathcal{P}(\mathbb{N})]^{<\omega}$: if $F$ has countable
pseudo-intersections, then $(F, \supseteq^*)$ does not Tukey dominate `Finset (Set ℕ)`. -/
theorem Filter.HasCountablePseudointersections.not_tukeyGe_finset_set_nat {α : Type*}
    {F : Filter α} (hF : F.HasCountablePseudointersections) :
    ¬ TukeyGe F.ModFiniteInclusionPoset (Finset (Set ℕ)) :=
  hF.not_tukeyGe_finset_of_infinite

/-- Every proper filter $F \le \mathrm{Filter.cofinite}$ on $\mathbb{N}$ satisfies
$(F, \supseteq) \ge_T \mathbb{N}$. -/
theorem Filter.tukeyGe_revInclusionPoset_nat_of_le_cofinite {F : Filter ℕ} [F.NeBot]
    (hF : F ≤ Filter.cofinite) :
    TukeyGe F.RevInclusionPoset ℕ := by
  have hge_fin : TukeyGe F.RevInclusionPoset (Finset ℕ) := by
    rw [Filter.tukeyGe_revInclusionPoset_finset_iff]
    refine ⟨fun n : ℕ ↦ Set.Ici n, fun n ↦
      hF (Filter.mem_cofinite.mpr (by rw [Set.compl_Ici]; exact Set.finite_lt_nat n)),
      fun S hS hmem ↦ ?_⟩
    rcases Filter.nonempty_of_mem hmem with ⟨m, hm⟩
    have hsub : S ⊆ Set.Iic m := fun n hn ↦ Set.mem_Ici.mp (Set.mem_iInter₂.mp hm n hn)
    exact hS ((Set.finite_le_nat m).subset hsub)
  exact hge_fin.trans (tukeyEquiv_iff_tukeyGe.mp tukeyEquiv_finset_nat_nat).1

/-- Every proper filter $F \le \mathrm{Filter.cofinite}$ on $\mathbb{N}$ with countable
pseudo-intersections satisfies strict absolute Tukey reducibility
$(F, \supseteq^*) <_T (F, \supseteq)$ (`PaperLib.Order.TukeyLt`). -/
theorem Filter.HasCountablePseudointersections.tukeyLt_of_le_cofinite {F : Filter ℕ} [F.NeBot]
    (hF_cof : F ≤ Filter.cofinite) (hF_pp : F.HasCountablePseudointersections) :
    TukeyLt F.ModFiniteInclusionPoset F.RevInclusionPoset := by
  rw [tukeyLt_iff_tukeyGe]
  exact ⟨Filter.tukeyGe_revInclusionPoset_modFiniteInclusionPoset F, fun hge ↦
    hF_pp.not_tukeyGe_nat
      (hge.trans (Filter.tukeyGe_revInclusionPoset_nat_of_le_cofinite hF_cof))⟩

/-- Relative-Tukey formulation of $(F, \supseteq^*) <_T (F, \supseteq)$ on universal subsets for
proper filters $F \le \mathrm{Filter.cofinite}$ on $\mathbb{N}$ with countable
pseudo-intersections. -/
theorem Filter.HasCountablePseudointersections.relTukeyLt_of_le_cofinite {F : Filter ℕ} [F.NeBot]
    (hF_cof : F ≤ Filter.cofinite) (hF_pp : F.HasCountablePseudointersections) :
    RelTukeyLt (Set.univ : Set F.ModFiniteInclusionPoset)
      (Set.univ : Set F.RevInclusionPoset) :=
  tukeyLt_iff.mp (hF_pp.tukeyLt_of_le_cofinite hF_cof)

/-- Strict absolute Tukey separation $(U, \supseteq^*) <_T (U, \supseteq)$
(`PaperLib.Order.TukeyLt`) for any ultrafilter $U$ on $\mathbb{N}$ refining `Filter.cofinite` with
countable pseudo-intersections. -/
theorem Ultrafilter.tukeyLt_modFinite_revInclusion_of_hasCountablePseudointersections
    {U : Ultrafilter ℕ} (hU_cof : (U : Filter ℕ) ≤ Filter.cofinite)
    (hU_pp : (U : Filter ℕ).HasCountablePseudointersections) :
    TukeyLt (U : Filter ℕ).ModFiniteInclusionPoset (U : Filter ℕ).RevInclusionPoset :=
  hU_pp.tukeyLt_of_le_cofinite hU_cof

/-- Relative-Tukey formulation of $(U, \supseteq^*) <_T (U, \supseteq)$ on universal subsets for any
ultrafilter $U$ on $\mathbb{N}$ refining `Filter.cofinite` with countable pseudo-intersections. -/
theorem Ultrafilter.relTukeyLt_modFinite_revInclusion_of_hasCountablePseudointersections
    {U : Ultrafilter ℕ} (hU_cof : (U : Filter ℕ) ≤ Filter.cofinite)
    (hU_pp : (U : Filter ℕ).HasCountablePseudointersections) :
    RelTukeyLt (Set.univ : Set (U : Filter ℕ).ModFiniteInclusionPoset)
      (Set.univ : Set (U : Filter ℕ).RevInclusionPoset) :=
  hU_pp.relTukeyLt_of_le_cofinite hU_cof

/-- Strict absolute Tukey separation $(U, \supseteq^*) <_T (U, \supseteq)$ for any free ultrafilter
(`Ultrafilter.IsFree`) on $\mathbb{N}$ with countable pseudo-intersections. -/
theorem Ultrafilter.IsFree.tukeyLt_of_hasCountablePseudointersections
    {U : Ultrafilter ℕ} (hU : U.IsFree)
    (hU_pp : (U : Filter ℕ).HasCountablePseudointersections) :
    TukeyLt (U : Filter ℕ).ModFiniteInclusionPoset (U : Filter ℕ).RevInclusionPoset :=
  hU_pp.tukeyLt_of_le_cofinite ((Ultrafilter.isFree_iff U).mp hU)

/-- Relative-Tukey formulation of $(U, \supseteq^*) <_T (U, \supseteq)$ for any free ultrafilter
(`Ultrafilter.IsFree`) on $\mathbb{N}$ with countable pseudo-intersections. -/
theorem Ultrafilter.IsFree.relTukeyLt_of_hasCountablePseudointersections
    {U : Ultrafilter ℕ} (hU : U.IsFree)
    (hU_pp : (U : Filter ℕ).HasCountablePseudointersections) :
    RelTukeyLt (Set.univ : Set (U : Filter ℕ).ModFiniteInclusionPoset)
      (Set.univ : Set (U : Filter ℕ).RevInclusionPoset) :=
  hU_pp.relTukeyLt_of_le_cofinite ((Ultrafilter.isFree_iff U).mp hU)

/-- On any type $\alpha$, `Filter.cofinite` has countable pseudo-intersections, witnessed by
`Set.univ`. -/
theorem Filter.hasCountablePseudointersections_cofinite (α : Type*) :
    (Filter.cofinite : Filter α).HasCountablePseudointersections :=
  fun _ hS ↦ ⟨Set.univ, Filter.univ_mem,
    fun n ↦ (Filter.mem_cofinite.mp (hS n)).subset fun _ h ↦ h.2⟩

/-- Positive non-vacuity witness: `Filter.HasCountablePseudointersections` holds on `ℕ` (witnessed
by `Filter.cofinite`). -/
theorem Filter.exists_hasCountablePseudointersections_nontrivial :
    ∃ α : Type, Nontrivial α ∧ ∃ F : Filter α, F.HasCountablePseudointersections :=
  ⟨ℕ, inferInstance, Filter.cofinite, Filter.hasCountablePseudointersections_cofinite ℕ⟩

/-- Negative non-tautology witness: `Filter.HasCountablePseudointersections` fails for the
first-coordinate tail filter on $\mathbb{N} \times \mathbb{N}$. -/
theorem Filter.exists_not_hasCountablePseudointersections_nontrivial :
    ∃ α : Type, Nontrivial α ∧ ∃ F : Filter α, ¬ F.HasCountablePseudointersections := by
  let S : ℕ → Set (ℕ × ℕ) := fun n ↦ {p : ℕ × ℕ | n ≤ p.1}
  let F : Filter (ℕ × ℕ) := ⨅ n : ℕ, Filter.principal (S n)
  refine ⟨ℕ × ℕ, inferInstance, F, fun h ↦ ?_⟩
  have hSF : ∀ n : ℕ, S n ∈ F := fun n ↦ Filter.mem_iInf_of_mem n (Filter.mem_principal_self _)
  rcases h S hSF with ⟨B, hBF, hfin⟩
  have hanti : Antitone fun n : ℕ ↦ Filter.principal (S n) :=
    fun m n hmn ↦ Filter.principal_mono.mpr fun p hp ↦ le_trans hmn hp
  have hmem : ∃ m : ℕ, S m ⊆ B := by
    simpa only [F, Filter.mem_iInf_of_directed hanti.directed_ge, Filter.mem_principal] using hBF
  rcases hmem with ⟨m, hm⟩
  have hinf : (B \ S (m + 1)).Infinite := by
    refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ (m, k))
      fun a b hab ↦ (Prod.mk.inj hab).2).mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨hm (le_rfl : m ≤ (m, k).1), fun hle : m + 1 ≤ m ↦ by omega⟩
  exact hinf (hfin (m + 1))

end CountablePseudointersections

section ModFiniteTukeyTop

open Cardinal Order PaperLib.Order

/-- A filter $F$ on $\alpha$ is *mod-finite Tukey-top* if $(F, \supseteq^*)$ is Tukey equivalent to
`Finset (Set α)` ($[\mathcal{P}(\alpha)]^{<\omega}$). -/
def Filter.IsModFiniteTukeyTop {α : Type*} (F : Filter α) : Prop :=
  TukeyEquiv F.ModFiniteInclusionPoset (Finset (Set α))

/-- Definitional unfolding of `Filter.IsModFiniteTukeyTop`. -/
lemma Filter.isModFiniteTukeyTop_def {α : Type*} (F : Filter α) :
    F.IsModFiniteTukeyTop = TukeyEquiv F.ModFiniteInclusionPoset (Finset (Set α)) :=
  rfl

/-- Logical equivalence unfolding `Filter.IsModFiniteTukeyTop`. -/
@[simp, grind =]
lemma Filter.isModFiniteTukeyTop_iff {α : Type*} {F : Filter α} :
    F.IsModFiniteTukeyTop ↔ TukeyEquiv F.ModFiniteInclusionPoset (Finset (Set α)) :=
  Iff.rfl

/-- Since `Finset (Set α)` always Tukey dominates $(F, \supseteq^*)$, `F.IsModFiniteTukeyTop` holds
if and only if $(F, \supseteq^*) \ge_T \mathrm{Finset}\ (\mathrm{Set}\ \alpha)$. -/
theorem Filter.isModFiniteTukeyTop_iff_tukeyGe_finset_set {α : Type*} {F : Filter α} :
    F.IsModFiniteTukeyTop ↔ TukeyGe F.ModFiniteInclusionPoset (Finset (Set α)) := by
  rw [Filter.isModFiniteTukeyTop_iff, tukeyEquiv_iff_tukeyGe]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Filter.tukeyGe_finset_set_modFiniteInclusionPoset F⟩⟩

/-- Every mod-finite Tukey-top filter is Tukey-top under reverse inclusion $\supseteq$. -/
theorem Filter.IsModFiniteTukeyTop.isTukeyTop {α : Type*} {F : Filter α}
    (h : F.IsModFiniteTukeyTop) : F.IsTukeyTop := by
  rw [Filter.isTukeyTop_iff_tukeyGe_finset_set]
  rw [Filter.isModFiniteTukeyTop_iff_tukeyGe_finset_set] at h
  exact Filter.tukeyGe_revInclusionPoset_finset_of_modFinite h

/-- Bijective pushforward downward invariance of `Filter.IsModFiniteTukeyTop`. -/
theorem Filter.IsModFiniteTukeyTop.of_map_eq_of_equiv {α β : Type*} (e : β ≃ α) {G : Filter β}
    {F : Filter α} (hmap : Filter.map e G = F) (hF : F.IsModFiniteTukeyTop) :
    G.IsModFiniteTukeyTop := by
  rw [Filter.isModFiniteTukeyTop_iff_tukeyGe_finset_set] at hF ⊢
  exact (Filter.tukeyGe_modFiniteInclusionPoset_of_map_eq hmap).trans
    (hF.trans (tukeyGe_finset_of_injective (Set.preimage_injective.mpr e.symm.surjective)))

/-- An ultrafilter $U$ on $\alpha$ is *mod-finite Tukey-top* if
$(U, \supseteq^*) \ge_T (V, \supseteq^*)$ for every ultrafilter $V$ on $\alpha$. -/
def Ultrafilter.IsModFiniteTukeyTop {α : Type*} (U : Ultrafilter α) : Prop :=
  ∀ V : Ultrafilter α,
    TukeyGe (U : Filter α).ModFiniteInclusionPoset (V : Filter α).ModFiniteInclusionPoset

/-- Definitional unfolding of `Ultrafilter.IsModFiniteTukeyTop`. -/
lemma Ultrafilter.isModFiniteTukeyTop_def {α : Type*} (U : Ultrafilter α) :
    U.IsModFiniteTukeyTop = ∀ V : Ultrafilter α,
      TukeyGe (U : Filter α).ModFiniteInclusionPoset (V : Filter α).ModFiniteInclusionPoset :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.IsModFiniteTukeyTop`. -/
@[simp, grind =]
lemma Ultrafilter.isModFiniteTukeyTop_iff {α : Type*} {U : Ultrafilter α} :
    U.IsModFiniteTukeyTop ↔
      ∀ V : Ultrafilter α,
        TukeyGe (U : Filter α).ModFiniteInclusionPoset (V : Filter α).ModFiniteInclusionPoset :=
  Iff.rfl

/-- **Fubini Lifting of Tukey Dominance**: if $(U, \supseteq) \ge_T \mathrm{Finset}\ I$ and every
fiber ultrafilter $V(a)$ on $\beta$ refines `Filter.cofinite`, then the Cartesian Fubini sum
`U.fubiniSum V` on $\alpha \times \beta$ satisfies
$(U.\mathrm{fubiniSum}\ V, \supseteq^*) \ge_T \mathrm{Finset}\ I$. -/
theorem Ultrafilter.tukeyGe_modFinite_fubiniSum_of_tukeyGe_revInclusion {α β I : Type*}
    {U : Ultrafilter α} {V : α → Ultrafilter β}
    (hV : ∀ a : α, (V a : Filter β) ≤ Filter.cofinite)
    (hU : TukeyGe (U : Filter α).RevInclusionPoset (Finset I)) :
    TukeyGe (U.fubiniSum V : Filter (α × β)).ModFiniteInclusionPoset (Finset I) := by
  rcases Filter.tukeyGe_revInclusionPoset_finset_iff.mp hU with ⟨A, hAU, hinf⟩
  rw [Filter.tukeyGe_modFiniteInclusionPoset_finset_iff]
  refine ⟨fun i ↦ Prod.fst ⁻¹' A i, fun i ↦ ?_, fun S hS ⟨C, hCW, hfin⟩ ↦ ?_⟩
  · rw [Ultrafilter.mem_coe, Ultrafilter.mem_fubiniSum_iff]
    refine Filter.mem_of_superset (hAU i) fun a ha ↦ ?_
    exact Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ ha
  · rw [Ultrafilter.mem_coe, Ultrafilter.mem_fubiniSum_iff] at hCW
    refine hinf S hS (Filter.mem_of_superset hCW fun a (ha : {b : β | (a, b) ∈ C} ∈ V a) ↦ ?_)
    rw [Set.mem_iInter₂]
    intro i hi
    by_contra hnotA
    have hb_inf : {b : β | (a, b) ∈ C}.Infinite := fun hb_fin ↦
      (Ultrafilter.isFree_iff_notMem_of_finite (V a)).mp
        ((Ultrafilter.isFree_iff (V a)).mpr (hV a)) _ hb_fin ha
    have hmap_inf : ((Prod.mk a) '' {b : β | (a, b) ∈ C}).Infinite :=
      hb_inf.image (Prod.mk_right_injective a).injOn
    refine hmap_inf ((hfin i hi).subset ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨hb, hnotA⟩

/-- `Ultrafilter.IsFree` form of Fubini lifting: if $(U, \supseteq) \ge_T \mathrm{Finset}\ I$ and
every $V(a)$ is free, then $(U.\mathrm{fubiniSum}\ V, \supseteq^*) \ge_T \mathrm{Finset}\ I$. -/
theorem Ultrafilter.tukeyGe_modFinite_fubiniSum_of_isFree {α β I : Type*}
    {U : Ultrafilter α} {V : α → Ultrafilter β} (hV : ∀ a : α, (V a).IsFree)
    (hU : TukeyGe (U : Filter α).RevInclusionPoset (Finset I)) :
    TukeyGe (U.fubiniSum V : Filter (α × β)).ModFiniteInclusionPoset (Finset I) :=
  Ultrafilter.tukeyGe_modFinite_fubiniSum_of_tukeyGe_revInclusion
    (fun a ↦ (Ultrafilter.isFree_iff (V a)).mp (hV a)) hU

/-- Fubini-product specialization: if $(U, \supseteq) \ge_T \mathrm{Finset}\ I$ and $W$ refines
`Filter.cofinite` on $\beta$, then $(U \cdot W, \supseteq^*) \ge_T \mathrm{Finset}\ I$. -/
theorem Ultrafilter.tukeyGe_modFinite_fubiniProd_of_tukeyGe_revInclusion {α β I : Type*}
    {U : Ultrafilter α} {W : Ultrafilter β} (hW : (W : Filter β) ≤ Filter.cofinite)
    (hU : TukeyGe (U : Filter α).RevInclusionPoset (Finset I)) :
    TukeyGe (U.fubiniProd W : Filter (α × β)).ModFiniteInclusionPoset (Finset I) := by
  rw [Ultrafilter.fubiniProd_def]
  exact Ultrafilter.tukeyGe_modFinite_fubiniSum_of_tukeyGe_revInclusion (fun _ ↦ hW) hU

/-- **Unconditional $\mathrm{ZFC}$ Existence of Mod-Finite Tukey-Top Ultrafilters**: every infinite
type $\alpha$ admits an ultrafilter $W$ refining `Filter.cofinite` such that both
$(W : \mathrm{Filter}\ \alpha)$ and $W$ are mod-finite Tukey-top under $\supseteq^*$. -/
theorem Ultrafilter.exists_le_cofinite_and_isModFiniteTukeyTop (α : Type*) [Infinite α] :
    ∃ W : Ultrafilter α,
      (W : Filter α) ≤ Filter.cofinite ∧
        (W : Filter α).IsModFiniteTukeyTop ∧
        W.IsModFiniteTukeyTop := by
  rcases Ultrafilter.exists_isTukeyTop_and_le_cofinite α with ⟨U, hU_cof, hU_filt, _⟩
  have hge : TukeyGe (U : Filter α).RevInclusionPoset (Finset (Set α)) :=
    Filter.isTukeyTop_iff_tukeyGe_finset_set.mp hU_filt
  have hprod : #(α × α) = #α := by
    rw [Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.mul_eq_self (Cardinal.infinite_iff.mp ‹Infinite α›)]
  rcases Cardinal.eq.mp hprod with ⟨e⟩
  let W₀ : Ultrafilter (α × α) := U.fubiniProd U
  let W : Ultrafilter α := W₀.map e
  have hW₀_cof : (W₀ : Filter (α × α)) ≤ Filter.cofinite :=
    Ultrafilter.fubiniProd_le_cofinite_right hU_cof
  have hW_cof : (W : Filter α) ≤ Filter.cofinite :=
    (Ultrafilter.RudinKeislerEquiv.of_equiv e W₀).symm.rudinKeislerLe.le_cofinite hW₀_cof
  have hW_ge_W₀ : TukeyGe (W : Filter α).ModFiniteInclusionPoset
      (W₀ : Filter (α × α)).ModFiniteInclusionPoset := by
    have hmap : Ultrafilter.map e.symm W = W₀ := by
      ext s
      simp [W]
    exact Ultrafilter.tukeyGe_modFiniteInclusionPoset_of_map_eq hmap
  have hW₀_ge : TukeyGe (W₀ : Filter (α × α)).ModFiniteInclusionPoset (Finset (Set α)) :=
    Ultrafilter.tukeyGe_modFinite_fubiniProd_of_tukeyGe_revInclusion hU_cof hge
  have hW_ge : TukeyGe (W : Filter α).ModFiniteInclusionPoset (Finset (Set α)) :=
    hW_ge_W₀.trans hW₀_ge
  exact ⟨W, hW_cof, Filter.isModFiniteTukeyTop_iff_tukeyGe_finset_set.mpr hW_ge, fun V ↦
    hW_ge.trans (Filter.tukeyGe_finset_set_modFiniteInclusionPoset (V : Filter α))⟩

/-- `Ultrafilter.IsFree` formulation of unconditional $\mathrm{ZFC}$ existence of mod-finite
Tukey-top ultrafilters on any infinite type $\alpha$. -/
theorem Ultrafilter.exists_isFree_and_isModFiniteTukeyTop (α : Type*) [Infinite α] :
    ∃ W : Ultrafilter α,
      W.IsFree ∧ (W : Filter α).IsModFiniteTukeyTop ∧ W.IsModFiniteTukeyTop := by
  rcases Ultrafilter.exists_le_cofinite_and_isModFiniteTukeyTop α with ⟨W, hW_cof, hW_f, hW⟩
  exact ⟨W, (Ultrafilter.isFree_iff W).mpr hW_cof, hW_f, hW⟩

/-- On any infinite type $\alpha$, `U.IsModFiniteTukeyTop` holds if and only if
`(U : Filter α).IsModFiniteTukeyTop` holds. -/
theorem Ultrafilter.isModFiniteTukeyTop_iff_filter_isModFiniteTukeyTop {α : Type*} [Infinite α]
    {U : Ultrafilter α} :
    U.IsModFiniteTukeyTop ↔ (U : Filter α).IsModFiniteTukeyTop := by
  rw [Filter.isModFiniteTukeyTop_iff_tukeyGe_finset_set]
  refine ⟨fun htop ↦ ?_, fun hge V ↦
    hge.trans (Filter.tukeyGe_finset_set_modFiniteInclusionPoset (V : Filter α))⟩
  rcases Ultrafilter.exists_le_cofinite_and_isModFiniteTukeyTop α with ⟨W, _, hW_filt, _⟩
  exact (htop W).trans (Filter.isModFiniteTukeyTop_iff_tukeyGe_finset_set.mp hW_filt)

/-- On any infinite type $\alpha$, `U.IsModFiniteTukeyTop` holds if and only if
$(U, \supseteq^*) \ge_T \mathrm{Finset}\ (\mathrm{Set}\ \alpha)$. -/
theorem Ultrafilter.isModFiniteTukeyTop_iff_tukeyGe_finset_set {α : Type*} [Infinite α]
    {U : Ultrafilter α} :
    U.IsModFiniteTukeyTop ↔ TukeyGe (U : Filter α).ModFiniteInclusionPoset (Finset (Set α)) :=
  Ultrafilter.isModFiniteTukeyTop_iff_filter_isModFiniteTukeyTop.trans
    Filter.isModFiniteTukeyTop_iff_tukeyGe_finset_set

/-- Three-way `List.TFAE` characterization of `Ultrafilter.IsModFiniteTukeyTop` on an infinite type
$\alpha$. -/
theorem Ultrafilter.isModFiniteTukeyTop_tfae {α : Type*} [Infinite α] (U : Ultrafilter α) :
    [U.IsModFiniteTukeyTop,
      TukeyEquiv (U : Filter α).ModFiniteInclusionPoset (Finset (Set α)),
      TukeyGe (U : Filter α).ModFiniteInclusionPoset (Finset (Set α))].TFAE := by
  tfae_have 1 ↔ 2 := Ultrafilter.isModFiniteTukeyTop_iff_filter_isModFiniteTukeyTop
  tfae_have 2 ↔ 3 := Filter.isModFiniteTukeyTop_iff_tukeyGe_finset_set
  tfae_finish

/-- Every mod-finite Tukey-top ultrafilter on an infinite type $\alpha$ is Tukey-top under reverse
inclusion $\supseteq$. -/
theorem Ultrafilter.IsModFiniteTukeyTop.isTukeyTop {α : Type*} [Infinite α] {U : Ultrafilter α}
    (h : U.IsModFiniteTukeyTop) : U.IsTukeyTop := by
  rw [Ultrafilter.isTukeyTop_iff_filter_isTukeyTop]
  exact (Ultrafilter.isModFiniteTukeyTop_iff_filter_isModFiniteTukeyTop.mp h).isTukeyTop

/-- Bijective pushforward invariance of `Ultrafilter.IsModFiniteTukeyTop` on infinite carriers. -/
theorem Ultrafilter.IsModFiniteTukeyTop.of_map_eq_of_equiv {α β : Type*} [Infinite α]
    (e : β ≃ α) {V : Ultrafilter β} {U : Ultrafilter α}
    (hmap : Ultrafilter.map e V = U) (hU : U.IsModFiniteTukeyTop) :
    V.IsModFiniteTukeyTop := by
  have : Infinite β := e.infinite_iff.mpr ‹Infinite α›
  rw [Ultrafilter.isModFiniteTukeyTop_iff_filter_isModFiniteTukeyTop] at hU ⊢
  exact hU.of_map_eq_of_equiv e (congrArg Ultrafilter.toFilter hmap)

/-- Positive non-vacuity witness: `Ultrafilter.IsModFiniteTukeyTop` holds on `ℕ`. -/
theorem Ultrafilter.exists_isModFiniteTukeyTop_nontrivial :
    ∃ α : Type, Nontrivial α ∧ ∃ U : Ultrafilter α, U.IsModFiniteTukeyTop := by
  rcases Ultrafilter.exists_le_cofinite_and_isModFiniteTukeyTop ℕ with ⟨U, _, _, hU⟩
  exact ⟨ℕ, inferInstance, U, hU⟩

/-- Negative non-tautology witness: `Ultrafilter.IsModFiniteTukeyTop` fails for `pure 0` on `ℕ`. -/
theorem Ultrafilter.exists_not_isModFiniteTukeyTop_nontrivial :
    ∃ α : Type, Nontrivial α ∧ ∃ U : Ultrafilter α, ¬ U.IsModFiniteTukeyTop :=
  ⟨ℕ, inferInstance, pure 0, fun h ↦ Ultrafilter.not_isTukeyTop_pure 0 h.isTukeyTop⟩

/-- Positive non-vacuity witness: `Filter.IsModFiniteTukeyTop` holds on `ℕ`. -/
theorem Filter.exists_isModFiniteTukeyTop_nontrivial :
    ∃ α : Type, Nontrivial α ∧ ∃ F : Filter α, F.IsModFiniteTukeyTop := by
  rcases Ultrafilter.exists_le_cofinite_and_isModFiniteTukeyTop ℕ with ⟨U, _, hF, _⟩
  exact ⟨ℕ, inferInstance, (U : Filter ℕ), hF⟩

/-- Negative non-tautology witness: `Filter.IsModFiniteTukeyTop` fails for `Filter.cofinite` on
`ℕ`. -/
theorem Filter.exists_not_isModFiniteTukeyTop_nontrivial :
    ∃ α : Type, Nontrivial α ∧ ∃ F : Filter α, ¬ F.IsModFiniteTukeyTop :=
  ⟨ℕ, inferInstance, Filter.cofinite, fun h ↦
    (Filter.hasCountablePseudointersections_cofinite ℕ).not_tukeyGe_finset_set_nat
      (Filter.isModFiniteTukeyTop_iff_tukeyGe_finset_set.mp h)⟩

end ModFiniteTukeyTop

section MilovichDichotomy

open Order PaperLib.Order

/-- **Milovich's Dichotomy**: every ultrafilter $U$ on any type $\alpha$ either has countable
pseudo-intersections or admits an ultrafilter $V$ on $\mathbb{N}$ refining `Filter.cofinite` such
that $(U, \supseteq^*) \ge_T (V, \supseteq)$. -/
theorem Ultrafilter.hasCountablePseudointersections_or_exists_tukeyGe_revInclusion {α : Type*}
    (U : Ultrafilter α) :
    (U : Filter α).HasCountablePseudointersections ∨
      ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ Filter.cofinite ∧
        TukeyGe (U : Filter α).ModFiniteInclusionPoset (V : Filter ℕ).RevInclusionPoset := by
  classical
  by_cases hpp : (U : Filter α).HasCountablePseudointersections
  · exact Or.inl hpp
  · refine Or.inr ?_
    rw [Filter.hasCountablePseudointersections_iff] at hpp
    push Not at hpp
    rcases hpp with ⟨S, hSU, hno⟩
    let D : ℕ → Set α := fun n ↦ (⋂ k ∈ Finset.range (n + 1), S k) \ (⋂ k : ℕ, S k)
    have hDU : ∀ n : ℕ, D n ∈ U := fun n ↦ by
      have h1 : (⋂ k ∈ Finset.range (n + 1), S k) ∈ U :=
        (Filter.biInter_finset_mem (Finset.range (n + 1))).mpr fun k _ ↦ hSU k
      have h2 : (⋂ k : ℕ, S k)ᶜ ∈ U := by
        rw [Ultrafilter.compl_mem_iff_notMem]
        intro hall
        rcases hno (⋂ k : ℕ, S k) hall with ⟨m, hm⟩
        exact hm (by simp [Set.sdiff_eq_empty.mpr (Set.iInter_subset S m)])
      exact Filter.inter_mem h1 h2
    have hex_not : ∀ x : α, ∃ n : ℕ, x ∉ D n := fun x ↦ by
      by_cases hx : ∀ k : ℕ, x ∈ S k
      · exact ⟨0, fun h0 ↦ h0.2 (Set.mem_iInter.mpr hx)⟩
      · push Not at hx
        rcases hx with ⟨k, hxk⟩
        exact ⟨k, fun h ↦
          hxk (Set.mem_iInter₂.mp h.1 k (Finset.mem_range.mpr (Nat.lt_succ_self k)))⟩
    let π : α → ℕ := fun x ↦ Nat.find (hex_not x)
    have hπ_gt : ∀ x n, x ∈ D n → n < π x := fun x n hxn ↦ by
      by_contra! hle
      exact Nat.find_spec (hex_not x) ⟨Set.mem_biInter fun k hk ↦ Set.mem_iInter₂.mp hxn.1 k
        (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hle 1))),
        hxn.2⟩
    have hVcof : (U.map π : Filter ℕ) ≤ Filter.cofinite := by
      intro s hs
      obtain ⟨M, hM⟩ := (Filter.mem_cofinite.mp hs).bddAbove
      rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
      refine Filter.mem_of_superset (hDU M) fun x hx ↦ ?_
      by_contra hxs
      exact not_lt_of_ge (hM hxs) (hπ_gt x M hx)
    have hfib : ∀ X ∈ U, {n : ℕ | (X ∩ π ⁻¹' {n}).Infinite} ∈ U.map π := by
      intro X hXU
      by_contra hnot
      have hcompl : {n : ℕ | (X ∩ π ⁻¹' {n}).Infinite}ᶜ ∈ U.map π :=
        Ultrafilter.compl_mem_iff_notMem.mpr hnot
      let Y : Set α := X ∩ π ⁻¹' {n : ℕ | (X ∩ π ⁻¹' {n}).Infinite}ᶜ
      have hYU : Y ∈ U := Filter.inter_mem hXU hcompl
      rcases hno Y hYU with ⟨m, hm⟩
      let fib : ℕ → Set α := fun k ↦ if (X ∩ π ⁻¹' {k}).Finite then X ∩ π ⁻¹' {k} else ∅
      have hfib_fin : ∀ k, (fib k).Finite := fun k ↦ by
        dsimp only [fib]
        split_ifs with hk
        · exact hk
        · exact Set.finite_empty
      refine hm (((Finset.range (m + 1)).finite_toSet.biUnion fun k _ ↦ hfib_fin k).subset ?_)
      intro x ⟨⟨hxX, hnot_inf⟩, hxSm⟩
      have hfin_x : (X ∩ π ⁻¹' {π x}).Finite := Set.not_infinite.mp hnot_inf
      have hxDm : x ∉ D m := fun hDm ↦
        hxSm (Set.mem_iInter₂.mp hDm.1 m (Finset.mem_range.mpr (Nat.lt_succ_self m)))
      have hπ_le : π x ≤ m := Nat.find_min' (hex_not x) hxDm
      refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hπ_le)) ?_
      have hfib_eq : fib (π x) = X ∩ π ⁻¹' {π x} := by simp [fib, hfin_x]
      rw [hfib_eq]
      exact ⟨hxX, rfl⟩
    refine ⟨U.map π, hVcof, ?_⟩
    rw [tukeyGe_iff_exists_isGaloisTukeyConnection]
    refine ⟨fun A ↦ Filter.ModFiniteInclusionPoset.ofMem (π ⁻¹' A.elem.val) A.elem.property,
      fun X ↦ Filter.RevInclusionPoset.ofMem {n : ℕ | (X.elem.val ∩ π ⁻¹' {n}).Infinite}
        (hfib X.elem.val X.elem.property), ?_⟩
    rw [isGaloisTukeyConnection_iff]
    intro A X hle n (hn : (X.elem.val ∩ π ⁻¹' {n}).Infinite)
    rw [Filter.ModFiniteInclusionPoset.le_iff] at hle
    by_contra hnA
    refine hn (hle.subset fun x ⟨hxX, hπx⟩ ↦ ⟨hxX, ?_⟩)
    intro hxA
    exact hnA ((Set.mem_singleton_iff.mp hπx) ▸ hxA)

/-- `Ultrafilter.IsFree` formulation of Milovich's dichotomy for any ultrafilter $U$ on $\alpha$. -/
theorem Ultrafilter.hasCountablePseudointersections_or_exists_isFree_tukeyGe {α : Type*}
    (U : Ultrafilter α) :
    (U : Filter α).HasCountablePseudointersections ∨
      ∃ V : Ultrafilter ℕ, V.IsFree ∧
        TukeyGe (U : Filter α).ModFiniteInclusionPoset (V : Filter ℕ).RevInclusionPoset := by
  rcases Ultrafilter.hasCountablePseudointersections_or_exists_tukeyGe_revInclusion U with
    hpp | ⟨V, hVcof, hge⟩
  · exact Or.inl hpp
  · exact Or.inr ⟨V, (Ultrafilter.isFree_iff V).mpr hVcof, hge⟩

/-- **Milovich's Mod-Finite Reformulation on $\mathbb{N}$**: every ultrafilter on $\mathbb{N}$
refining `Filter.cofinite` is mod-finite Tukey-top under $\supseteq^*$ if and only if every
ultrafilter on $\mathbb{N}$ refining `Filter.cofinite` is Tukey-top under $\supseteq$ and no
ultrafilter on $\mathbb{N}$ refining `Filter.cofinite` has countable pseudo-intersections. -/
theorem Ultrafilter.forall_isModFiniteTukeyTop_iff_forall_isTukeyTop_and_not_pPoint :
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite → U.IsModFiniteTukeyTop) ↔
      ((∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite → U.IsTukeyTop) ∧
        ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
          ¬ (U : Filter ℕ).HasCountablePseudointersections) := by
  refine ⟨fun hall ↦ ⟨fun U hU ↦ (hall U hU).isTukeyTop, fun U hU hpp ↦ ?_⟩,
    fun ⟨htop, hnopp⟩ U hU ↦ ?_⟩
  · exact hpp.not_tukeyGe_finset_set_nat
      (Ultrafilter.isModFiniteTukeyTop_iff_tukeyGe_finset_set.mp (hall U hU))
  · rcases Ultrafilter.hasCountablePseudointersections_or_exists_tukeyGe_revInclusion U with
      hpp | ⟨V, hVcof, hgeV⟩
    · exact False.elim (hnopp U hU hpp)
    · have hVfilt : TukeyGe (V : Filter ℕ).RevInclusionPoset (Finset (Set ℕ)) :=
        Filter.isTukeyTop_iff_tukeyGe_finset_set.mp
          (Ultrafilter.isTukeyTop_iff_filter_isTukeyTop.mp (htop V hVcof))
      exact Ultrafilter.isModFiniteTukeyTop_iff_tukeyGe_finset_set.mpr (hgeV.trans hVfilt)

/-- `Ultrafilter.IsFree` formulation of Milovich's mod-finite reformulation on $\mathbb{N}$. -/
theorem Ultrafilter.forall_isFree_isModFiniteTukeyTop_iff :
    (∀ U : Ultrafilter ℕ, U.IsFree → U.IsModFiniteTukeyTop) ↔
      ((∀ U : Ultrafilter ℕ, U.IsFree → U.IsTukeyTop) ∧
        ∀ U : Ultrafilter ℕ, U.IsFree → ¬ (U : Filter ℕ).HasCountablePseudointersections) := by
  simp only [Ultrafilter.isFree_iff]
  exact Ultrafilter.forall_isModFiniteTukeyTop_iff_forall_isTukeyTop_and_not_pPoint

end MilovichDichotomy

section StoneCechHomeomorphInvariance

open Order PaperLib.Order Topology

/-- Homeomorphism invariance of neighborhood reverse-inclusion posets: any homeomorphism
$h : X \simeq_t Y$ induces $(\mathcal{N}(x), \supseteq) \equiv_T (\mathcal{N}(h(x)), \supseteq)$ at
each point $x \in X$. -/
theorem Order.tukeyEquiv_nhds_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (x : X) :
    TukeyEquiv (𝓝 x).RevInclusionPoset (𝓝 (h x)).RevInclusionPoset := by
  rw [tukeyEquiv_iff_tukeyGe]
  refine ⟨Filter.tukeyGe_revInclusionPoset_of_map_eq (h.map_nhds_eq x), ?_⟩
  have hsymm : Filter.map h.symm (𝓝 (h x)) = 𝓝 x := by
    simp [h.symm.map_nhds_eq (h x)]
  exact Filter.tukeyGe_revInclusionPoset_of_map_eq hsymm

/-- In the Stone–Čech compactification $\beta\alpha$ (`Ultrafilter α`), the neighborhood filter
$\mathcal{N}(U)$ at any ultrafilter $U$ satisfies
$(\mathcal{N}(U), \supseteq) \equiv_T (U, \supseteq)$. -/
theorem Ultrafilter.tukeyEquiv_nhds_revInclusionPoset {α : Type*} (U : Ultrafilter α) :
    TukeyEquiv (𝓝 U).RevInclusionPoset (U : Filter α).RevInclusionPoset := by
  rw [tukeyEquiv_iff_tukeyGe, tukeyGe_iff_exists_isGaloisTukeyConnection,
    tukeyGe_iff_exists_isGaloisTukeyConnection]
  have hbasis : ∀ N : (𝓝 U).RevInclusionPoset,
      ∃ s : Set α, s ∈ U ∧ {V : Ultrafilter α | s ∈ V} ⊆ N.elem.val := fun N ↦ by
    rcases (TopologicalSpace.IsTopologicalBasis.mem_nhds_iff ultrafilterBasis_is_basis).mp
        N.elem.property
      with ⟨W, ⟨s, rfl⟩, hUs, hWN⟩
    exact ⟨s, hUs, hWN⟩
  choose s hs hsub using hbasis
  refine ⟨⟨fun A ↦ Filter.RevInclusionPoset.ofMem {V : Ultrafilter α | A.elem.val ∈ V}
      ((ultrafilter_isOpen_basic A.elem.val).mem_nhds A.elem.property),
    fun N ↦ Filter.RevInclusionPoset.ofMem (s N) (hs N), ?_⟩,
    ⟨fun N ↦ Filter.RevInclusionPoset.ofMem (s N) (hs N),
      fun A ↦ Filter.RevInclusionPoset.ofMem {V : Ultrafilter α | A.elem.val ∈ V}
        ((ultrafilter_isOpen_basic A.elem.val).mem_nhds A.elem.property), ?_⟩⟩
  · rw [isGaloisTukeyConnection_iff]
    intro A N hle
    rw [Filter.RevInclusionPoset.le_iff] at hle ⊢
    intro x hx
    by_contra hxA
    have hpure : (pure x : Ultrafilter α) ∈ {V : Ultrafilter α | s N ∈ V} := hx
    have hmem : (pure x : Ultrafilter α) ∈ {V : Ultrafilter α | A.elem.val ∈ V} :=
      hle (hsub N hpure)
    exact hxA hmem
  · rw [isGaloisTukeyConnection_iff]
    intro N A hle
    rw [Filter.RevInclusionPoset.le_iff] at hle ⊢
    intro V hVA
    exact hsub N (Filter.mem_of_superset hVA hle)

/-- **Topological Homeomorphism Invariance of `Ultrafilter.IsTukeyTop` on $\beta\alpha$**: every
self-homeomorphism $h$ of `Ultrafilter α` preserves `Ultrafilter.IsTukeyTop`. -/
theorem Ultrafilter.isTukeyTop_of_homeomorph_ultrafilter {α : Type*} [Infinite α]
    (h : Ultrafilter α ≃ₜ Ultrafilter α) {U : Ultrafilter α} (hU : U.IsTukeyTop) :
    (h U).IsTukeyTop := by
  rw [Ultrafilter.isTukeyTop_iff_filter_isTukeyTop, Filter.isTukeyTop_iff] at hU ⊢
  exact (Ultrafilter.tukeyEquiv_nhds_revInclusionPoset (h U)).symm.trans
    ((tukeyEquiv_nhds_of_homeomorph h U).symm.trans
      ((Ultrafilter.tukeyEquiv_nhds_revInclusionPoset U).trans hU))

private def homeomorphSubtypeIsFreeCofinite (α : Type*) :
    {U : Ultrafilter α // U.IsFree} ≃ₜ {U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite} where
  toFun p := ⟨p.val, (Ultrafilter.isFree_iff p.val).mp p.property⟩
  invFun p := ⟨p.val, (Ultrafilter.isFree_iff p.val).mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-- In the Stone–Čech remainder $\beta\alpha \setminus \alpha$ of ultrafilters refining
`Filter.cofinite` equipped with the subspace topology, the neighborhood filter $\mathcal{N}(p)$ at
each point $p$ satisfies $(\mathcal{N}(p), \supseteq) \equiv_T (p, \supseteq^*)$. -/
theorem Ultrafilter.tukeyEquiv_nhds_subtype_cofinite_modFiniteInclusionPoset {α : Type*}
    (p : {U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite}) :
    TukeyEquiv (𝓝 p).RevInclusionPoset (p.val : Filter α).ModFiniteInclusionPoset := by
  rw [tukeyEquiv_iff_tukeyGe, tukeyGe_iff_exists_isGaloisTukeyConnection,
    tukeyGe_iff_exists_isGaloisTukeyConnection]
  have hbasis0 : ∀ (M : Set {U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite}),
      M ∈ 𝓝 p → ∃ s : Set α, s ∈ p.val ∧
        {q : {U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite} | s ∈ q.val} ⊆ M :=
    fun M hmem ↦ by
      rw [nhds_induced, Filter.mem_comap] at hmem
      rcases hmem with ⟨V, hVp, hVM⟩
      rcases (TopologicalSpace.IsTopologicalBasis.mem_nhds_iff ultrafilterBasis_is_basis).mp hVp
        with ⟨W, ⟨s, rfl⟩, hps, hWV⟩
      exact ⟨s, hps, fun q hq ↦ hVM (hWV hq)⟩
  choose s hs hsub using fun N : (𝓝 p).RevInclusionPoset ↦ hbasis0 N.elem.val N.elem.property
  refine ⟨⟨fun A ↦ Filter.RevInclusionPoset.ofMem
      {q : {U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite} | A.elem.val ∈ q.val}
      ((isOpen_induced (ultrafilter_isOpen_basic A.elem.val)).mem_nhds A.elem.property),
    fun N ↦ Filter.ModFiniteInclusionPoset.ofMem (s N) (hs N), ?_⟩,
    ⟨fun N ↦ Filter.ModFiniteInclusionPoset.ofMem (s N) (hs N),
      fun A ↦ Filter.RevInclusionPoset.ofMem
        {q : {U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite} | A.elem.val ∈ q.val}
        ((isOpen_induced (ultrafilter_isOpen_basic A.elem.val)).mem_nhds A.elem.property), ?_⟩⟩
  · rw [isGaloisTukeyConnection_iff]
    intro A N hle
    rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem] at hle
    rw [Filter.ModFiniteInclusionPoset.le_iff, Filter.ModFiniteInclusionPoset.elem_val_ofMem]
    by_contra hinf
    have hinf' : Set.Infinite (s N \ A.elem.val) := hinf
    have : (Filter.principal (s N \ A.elem.val) ⊓ Filter.cofinite).NeBot := by
      rw [Filter.inf_neBot_iff]
      intro u hu v hv
      rcases (hinf'.sdiff (Filter.mem_cofinite.mp hv)).nonempty with ⟨x, hx1, hx2⟩
      exact ⟨x, Filter.mem_principal.mp hu hx1, not_not.mp hx2⟩
    rcases Ultrafilter.exists_le (Filter.principal
        (s N \ A.elem.val) ⊓ Filter.cofinite) with ⟨q, hq⟩
    have hqcof : (q : Filter α) ≤ Filter.cofinite := hq.trans inf_le_right
    have hqdiff : s N \ A.elem.val ∈ q := Filter.le_principal_iff.mp (hq.trans inf_le_left)
    let qsub : {U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite} := ⟨q, hqcof⟩
    have hqA : A.elem.val ∈ q :=
      hle (hsub N (Filter.mem_of_superset hqdiff Set.sdiff_subset : s N ∈ qsub.val))
    have hqAc : A.elem.valᶜ ∈ q := Filter.mem_of_superset hqdiff fun _ hx ↦ hx.2
    exact q.empty_notMem (by simpa using Filter.inter_mem hqA hqAc)
  · rw [isGaloisTukeyConnection_iff]
    intro N A hle
    rw [Filter.ModFiniteInclusionPoset.le_iff, Filter.ModFiniteInclusionPoset.elem_val_ofMem] at hle
    rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem]
    intro q (hqA : A.elem.val ∈ q.val)
    refine hsub N ?_
    have hcompl : (A.elem.val \ s N)ᶜ ∈ q.val :=
        q.property (Filter.mem_cofinite.mpr (by simpa using hle))
    exact Filter.mem_of_superset (Filter.inter_mem hqA hcompl) fun x ⟨hxA, hxnot⟩ ↦ by
      by_contra hxs
      exact hxnot ⟨hxA, hxs⟩

/-- In the Stone–Čech remainder `{U : Ultrafilter α // U.IsFree}` of free ultrafilters equipped
with the subspace topology, the neighborhood filter $\mathcal{N}(p)$ at each free ultrafilter $p$
satisfies $(\mathcal{N}(p), \supseteq) \equiv_T (p, \supseteq^*)$. -/
theorem Ultrafilter.tukeyEquiv_nhds_subtype_isFree_modFiniteInclusionPoset {α : Type*}
    (p : {U : Ultrafilter α // U.IsFree}) :
    TukeyEquiv (𝓝 p).RevInclusionPoset (p.val : Filter α).ModFiniteInclusionPoset :=
  (tukeyEquiv_nhds_of_homeomorph (homeomorphSubtypeIsFreeCofinite α) p).trans
    (Ultrafilter.tukeyEquiv_nhds_subtype_cofinite_modFiniteInclusionPoset
      (homeomorphSubtypeIsFreeCofinite α p))

/-- **Milovich's Automorphism Invariance on $\beta\alpha \setminus \alpha$** (`Filter.cofinite`
subtype): every self-homeomorphism of `{U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite}`
preserves `Ultrafilter.IsModFiniteTukeyTop`. -/
theorem Ultrafilter.isModFiniteTukeyTop_of_homeomorph_remainder_cofinite {α : Type*} [Infinite α]
    (h : {U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite} ≃ₜ
      {U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite})
    (p : {U : Ultrafilter α // (U : Filter α) ≤ Filter.cofinite})
    (hp : p.val.IsModFiniteTukeyTop) :
    (h p).val.IsModFiniteTukeyTop := by
  rw [Ultrafilter.isModFiniteTukeyTop_iff_filter_isModFiniteTukeyTop,
    Filter.isModFiniteTukeyTop_iff] at hp ⊢
  exact (Ultrafilter.tukeyEquiv_nhds_subtype_cofinite_modFiniteInclusionPoset (h p)).symm.trans
    ((tukeyEquiv_nhds_of_homeomorph h p).symm.trans
      ((Ultrafilter.tukeyEquiv_nhds_subtype_cofinite_modFiniteInclusionPoset p).trans hp))

/-- **Milovich's Automorphism Invariance on $\beta\alpha \setminus \alpha$** (`Ultrafilter.IsFree`
subtype): every self-homeomorphism of `{U : Ultrafilter α // U.IsFree}` preserves
`Ultrafilter.IsModFiniteTukeyTop`. -/
theorem Ultrafilter.isModFiniteTukeyTop_of_homeomorph_remainder {α : Type*} [Infinite α]
    (h : {U : Ultrafilter α // U.IsFree} ≃ₜ {U : Ultrafilter α // U.IsFree})
    (p : {U : Ultrafilter α // U.IsFree})
    (hp : p.val.IsModFiniteTukeyTop) :
    (h p).val.IsModFiniteTukeyTop := by
  rw [Ultrafilter.isModFiniteTukeyTop_iff_filter_isModFiniteTukeyTop,
    Filter.isModFiniteTukeyTop_iff] at hp ⊢
  exact (Ultrafilter.tukeyEquiv_nhds_subtype_isFree_modFiniteInclusionPoset (h p)).symm.trans
    ((tukeyEquiv_nhds_of_homeomorph h p).symm.trans
      ((Ultrafilter.tukeyEquiv_nhds_subtype_isFree_modFiniteInclusionPoset p).trans hp))

end StoneCechHomeomorphInvariance
