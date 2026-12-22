module

public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Sort

import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Gap Numbers and Wei's Generalized Hamming Weight Duality

This module defines the generalized Hamming weight set, complementary gap set, and ordered gap
numbers $g_1(\mathcal{C}) < \dots < g_{n-k}(\mathcal{C})$, proves Wei's duality theorem relating
the generalized Hamming weights of $\mathcal{C}$ and $\mathcal{C}^{\perp}$, and establishes the
dual-gap formulas for $d_i(\mathcal{C})$ and $d_{\min}(\mathcal{C})$.

## Main declarations

* `TauCeti.ghwFinset`, `TauCeti.ghwSet`, `TauCeti.gapFinset`, `TauCeti.gapSet`,
  `TauCeti.gapNumber`: the GHW set $\{d_i : 1 \le i \le k\}$, complementary gap set
  $[n] \setminus \{d_i : 1 \le i \le k\}$, and 1-indexed ordered gap sequence $g_1 < \dots <
  g_{n-k}$.
* `TauCeti.ghwFinset_eq_sdiff_image_euclideanDual`,
  `TauCeti.ghwSet_eq_Icc_diff_image_euclideanDual`: Wei's duality relation
  $\{d_i : 1 \le i \le k\} = [n] \setminus \{n + 1 - d_j^{\perp} : 1 \le j \le n - k\}$.
* `TauCeti.generalizedHammingWeight_add_gapNumber_euclideanDual`,
  `TauCeti.generalizedHammingWeight_eq_sub_gapNumber_euclideanDual`,
  `TauCeti.hammingMinDist_eq_sub_largest_gapNumber_euclideanDual`: gap reformulations
  $d_i(\mathcal{C}) = (n + 1) - g^{\perp}_{k - i + 1}$ and
  $d_{\min}(\mathcal{C}) = (n + 1) - g^{\perp}_k$.
* `TauCeti.card_filter_gapFinset_le_of_generalizedHammingWeight_eq`,
  `TauCeti.largest_gapNumber_ge_of_generalizedHammingWeight_euclideanDual_le`: dual gap counting
  below $d_r^{\perp}$ and resulting lower bound on $g_k^{\perp}$.
-/

public section

namespace TauCeti

section WeiDuality

variable {F ι : Type*} [Field F]

/-- The finite set $\{d_i(C) \mid 1 \le i \le \mathrm{finrank}_F(C)\}$ of generalized Hamming
weights of $C$. -/
noncomputable def ghwFinset (C : LinearCode F ι) : Finset ℕ :=
  (Finset.Icc 1 (Module.finrank F C)).image (generalizedHammingWeight C)

/-- Defining equation for `ghwFinset`. -/
theorem ghwFinset_def (C : LinearCode F ι) :
    ghwFinset C = (Finset.Icc 1 (Module.finrank F C)).image (generalizedHammingWeight C) := by
  rfl

/-- Set coercion `{d_i(C) | 1 ≤ i ≤ finrank F C}` of `ghwFinset C`. -/
noncomputable def ghwSet (C : LinearCode F ι) : Set ℕ :=
  (ghwFinset C : Set ℕ)

/-- Defining equation for `ghwSet`. -/
theorem ghwSet_def (C : LinearCode F ι) :
    ghwSet C = (ghwFinset C : Set ℕ) := by
  rfl

/-- Membership in `ghwFinset C`. -/
@[simp, grind =]
theorem mem_ghwFinset {C : LinearCode F ι} {d : ℕ} :
    d ∈ ghwFinset C ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ Module.finrank F C ∧ generalizedHammingWeight C i = d := by
  simp [ghwFinset_def, and_assoc]

/-- Membership in `ghwSet C`. -/
@[simp, grind =]
theorem mem_ghwSet {C : LinearCode F ι} {d : ℕ} :
    d ∈ ghwSet C ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ Module.finrank F C ∧ generalizedHammingWeight C i = d := by
  simp [ghwSet_def]

/-- Every element of `ghwFinset C` lies in `Finset.Icc 1 (Fintype.card ι)`. -/
theorem ghwFinset_subset_Icc [Fintype ι] (C : LinearCode F ι) :
    ghwFinset C ⊆ Finset.Icc 1 (Fintype.card ι) := by
  intro d hd
  rcases mem_ghwFinset.mp hd with ⟨i, hi1, hik, rfl⟩
  exact Finset.mem_Icc.mpr ⟨one_le_generalizedHammingWeight C hi1 hik,
    generalizedHammingWeight_le_card C hik⟩

/-- `ghwFinset C` has cardinality equal to `Module.finrank F C`. -/
@[simp, grind =]
theorem card_ghwFinset [Finite ι] (C : LinearCode F ι) :
    (ghwFinset C).card = Module.finrank F C := by
  rw [ghwFinset_def, Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj hij
      -- strict monotonicity gives injectivity
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (generalizedHammingWeight_strictMonoOn C hlt hj.2).ne
    · rfl
    · exact absurd hij (generalizedHammingWeight_strictMonoOn C hgt hi.2).ne'

/-- The finite set of gap numbers $[n] \setminus \{d_i(C) \mid 1 \le i \le k\}$ of $C$. -/
noncomputable def gapFinset [Fintype ι] (C : LinearCode F ι) : Finset ℕ :=
  Finset.Icc 1 (Fintype.card ι) \ ghwFinset C

/-- Defining equation for `gapFinset`. -/
theorem gapFinset_def [Fintype ι] (C : LinearCode F ι) :
    gapFinset C = Finset.Icc 1 (Fintype.card ι) \ ghwFinset C := by
  rfl

/-- Set of gap numbers `[n] \ ghwSet C`. -/
noncomputable def gapSet [Fintype ι] (C : LinearCode F ι) : Set ℕ :=
  (gapFinset C : Set ℕ)

/-- Defining equation for `gapSet`. -/
theorem gapSet_def [Fintype ι] (C : LinearCode F ι) :
    gapSet C = (gapFinset C : Set ℕ) := by
  rfl

/-- Membership in `gapFinset C`. -/
@[simp, grind =]
theorem mem_gapFinset [Fintype ι] {C : LinearCode F ι} {g : ℕ} :
    g ∈ gapFinset C ↔ 1 ≤ g ∧ g ≤ Fintype.card ι ∧ g ∉ ghwFinset C := by
  simp [gapFinset_def, and_assoc]

/-- `gapSet C` equals `Set.Icc 1 (Fintype.card ι) \ ghwSet C`. -/
theorem gapSet_eq_Icc_diff_ghwSet [Fintype ι] (C : LinearCode F ι) :
    gapSet C = Set.Icc 1 (Fintype.card ι) \ ghwSet C := by
  ext g
  simp [gapSet_def, ghwSet_def, gapFinset_def]

/-- `gapFinset C` has cardinality `Fintype.card ι - Module.finrank F C`. -/
@[simp, grind =]
theorem card_gapFinset [Fintype ι] (C : LinearCode F ι) :
    (gapFinset C).card = Fintype.card ι - Module.finrank F C := by
  rw [gapFinset_def, Finset.card_sdiff_of_subset (ghwFinset_subset_Icc C)]
  simp

/-- The 1-indexed $i$-th gap number $g_i(C)$ ($1 \le i \le n - k$) of a linear code $C$, returning
`0` outside `[1, n - k]`. -/
noncomputable def gapNumber [Fintype ι] (C : LinearCode F ι) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ (gapFinset C).card then
    (gapFinset C).orderEmbOfFin rfl ⟨i - 1, by omega⟩
  else
    0

/-- Defining equation for `gapNumber`. -/
theorem gapNumber_def [Fintype ι] (C : LinearCode F ι) (i : ℕ) :
    gapNumber C i =
      if h : 1 ≤ i ∧ i ≤ (gapFinset C).card then
        (gapFinset C).orderEmbOfFin rfl ⟨i - 1, by omega⟩
      else
        0 := by
  rfl

/-- Strict monotonicity of `gapNumber C` on `1 ≤ i < j ≤ n - k`. -/
theorem gapNumber_strictMonoOn [Fintype ι] (C : LinearCode F ι) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ Fintype.card ι - Module.finrank F C) :
    gapNumber C i < gapNumber C j := by
  have hj_card : j ≤ (gapFinset C).card := by rwa [card_gapFinset]
  have hi_card : i ≤ (gapFinset C).card := by omega
  have hj1 : 1 ≤ j := by omega
  simp only [gapNumber_def, hi1, hi_card, hj1, hj_card, and_self, ↓reduceDIte]
  exact ((gapFinset C).orderEmbOfFin rfl).strictMono (by simp; omega)

/-- Every valid gap number `gapNumber C i` (`1 ≤ i ≤ n - k`) belongs to `gapFinset C`. -/
theorem gapNumber_mem_gapFinset [Fintype ι] (C : LinearCode F ι) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ Fintype.card ι - Module.finrank F C) :
    gapNumber C i ∈ gapFinset C := by
  have hi_card : i ≤ (gapFinset C).card := by rwa [card_gapFinset]
  simp only [gapNumber_def, hi1, hi_card, and_self, ↓reduceDIte]
  exact Finset.orderEmbOfFin_mem (gapFinset C) rfl _

/-- The 1-indexed gap sequence `{g_i(C) | 1 ≤ i ≤ n - k}` enumerates `gapFinset C`. -/
theorem image_gapNumber_eq_gapFinset [Fintype ι] (C : LinearCode F ι) :
    (Finset.Icc 1 (Fintype.card ι - Module.finrank F C)).image (gapNumber C) = gapFinset C := by
  apply Finset.eq_of_subset_of_card_le
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    exact gapNumber_mem_gapFinset C hi.1 hi.2
  · rw [Finset.card_image_of_injOn, card_gapFinset]
    · simp
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (gapNumber_strictMonoOn C hi.1 hlt hj.2).ne
      · rfl
      · exact absurd hij (gapNumber_strictMonoOn C hj.1 hgt hi.2).ne'

private noncomputable def maxShortenDim [Fintype ι] (C : LinearCode F ι) (s : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset ι).powersetCard s).sup
    fun T : Finset ι ↦ Module.finrank F (shorten C (T : Set ι))

private lemma le_maxShortenDim_iff [Fintype ι] (C : LinearCode F ι) {r s : ℕ}
    (hs : s ≤ Fintype.card ι) :
    r ≤ maxShortenDim C s ↔
      ∃ S : Set ι, S.ncard = s ∧ r ≤ Module.finrank F (shorten C S) := by
  classical
  have hne : ((Finset.univ : Finset ι).powersetCard s).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hs)
  obtain ⟨T₀, hT₀, hsup⟩ :=
    Finset.exists_mem_eq_sup ((Finset.univ : Finset ι).powersetCard s) hne
      (fun T : Finset ι ↦ Module.finrank F (shorten C (T : Set ι)))
  have hdef : maxShortenDim C s =
      ((Finset.univ : Finset ι).powersetCard s).sup
        (fun T : Finset ι ↦ Module.finrank F (shorten C (T : Set ι))) := by
    unfold maxShortenDim
    congr!
  constructor
  · intro hr
    rw [hdef, hsup] at hr
    exact ⟨(T₀ : Set ι), by simpa using (Finset.mem_powersetCard.mp hT₀).2, hr⟩
  · rintro ⟨S, hScard, hrS⟩
    let T : Finset ι := S.toFinset
    have hTmem : T ∈ (Finset.univ : Finset ι).powersetCard s := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ T, ?_⟩
      rwa [← Set.ncard_eq_toFinset_card' S]
    have hTS : (T : Set ι) = S := Set.coe_toFinset S
    rw [hdef]
    refine hrS.trans ?_
    rw [← hTS]
    exact Finset.le_sup (f := fun U : Finset ι ↦ Module.finrank F (shorten C (U : Set ι))) hTmem

private lemma generalizedHammingWeight_le_iff_le_maxShortenDim [Fintype ι] (C : LinearCode F ι)
    {r s : ℕ} (hr : r ≤ Module.finrank F C) (hs : s ≤ Fintype.card ι) :
    generalizedHammingWeight C r ≤ s ↔ r ≤ maxShortenDim C s :=
  (generalizedHammingWeight_le_iff_exists_shorten hr hs).trans (le_maxShortenDim_iff C hs).symm

private lemma maxShortenDim_le_finrank [Fintype ι] (C : LinearCode F ι) {s : ℕ}
    (hs : s ≤ Fintype.card ι) :
    maxShortenDim C s ≤ Module.finrank F C := by
  rcases (le_maxShortenDim_iff C hs).mp le_rfl with ⟨S, _, hle⟩
  exact hle.trans (finrank_shorten_le C S)

private lemma maxShortenDim_mono_step [Fintype ι] (C : LinearCode F ι) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ Fintype.card ι) :
    maxShortenDim C (m - 1) ≤ maxShortenDim C m := by
  classical
  rcases (le_maxShortenDim_iff C (by omega : m - 1 ≤ Fintype.card ι)).mp le_rfl with
    ⟨S, hScard, hle⟩
  let T : Finset ι := S.toFinset
  have hTcard : T.card = m - 1 := by rwa [← Set.ncard_eq_toFinset_card' S]
  obtain ⟨U, hTU, hUcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ T) (by omega : T.card ≤ m)
      (by simpa using hm)
  have hSU : S ⊆ (U : Set ι) := fun x hx ↦ Finset.mem_coe.mpr (hTU (Set.mem_toFinset.mpr hx))
  have hmono : Module.finrank F (shorten C S) ≤ Module.finrank F (shorten C (U : Set ι)) := by
    rw [finrank_shorten_eq, finrank_shorten_eq]
    exact Submodule.finrank_mono (inf_le_inf_left C fun x hx i hiU ↦ hx i fun hiS ↦ hiU (hSU hiS))
  exact (le_maxShortenDim_iff C hm).mpr ⟨(U : Set ι), by simpa using hUcard, hle.trans hmono⟩

private lemma maxShortenDim_le_succ_step [Fintype ι] (C : LinearCode F ι) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ Fintype.card ι) :
    maxShortenDim C m ≤ maxShortenDim C (m - 1) + 1 := by
  rcases (le_maxShortenDim_iff C hm).mp le_rfl with ⟨S, hScard, hle⟩
  obtain ⟨i₀, hi₀⟩ : S.Nonempty := (Set.ncard_pos).mp (by omega)
  let S' : Set ι := S \ {i₀}
  have hS'card : S'.ncard = m - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hi₀, hScard]
  let N : LinearCode F ι := C ⊓ Submodule.pi Sᶜ fun _ ↦ (⊥ : Submodule F F)
  let N' : LinearCode F ι := C ⊓ Submodule.pi S'ᶜ fun _ ↦ (⊥ : Submodule F F)
  let φ : N →ₗ[F] F := (LinearMap.proj i₀).comp N.subtype
  have hker_le : (LinearMap.ker φ).map N.subtype ≤ N' := by
    rintro x ⟨u, hu_ker, rfl⟩
    refine ⟨u.property.1, Submodule.mem_pi.mpr fun j hj ↦ ?_⟩
    by_cases hji₀ : j = i₀
    · subst hji₀
      simpa [φ] using LinearMap.mem_ker.mp hu_ker
    · exact Submodule.mem_pi.mp u.property.2 j fun hj_in ↦ hj ⟨hj_in, hji₀⟩
  have hrn := φ.finrank_range_add_finrank_ker
  have hrange_le : Module.finrank F (LinearMap.range φ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
  have hker_dim : Module.finrank F (LinearMap.ker φ) ≤ Module.finrank F N' := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono hker_le
  have hN : Module.finrank F (shorten C S) = Module.finrank F N := finrank_shorten_eq C S
  have hN' : Module.finrank F (shorten C S') = Module.finrank F N' := finrank_shorten_eq C S'
  have hS'_le : Module.finrank F (shorten C S') ≤ maxShortenDim C (m - 1) := by
    by_contra hlt
    push Not at hlt
    have hex : maxShortenDim C (m - 1) + 1 ≤ maxShortenDim C (m - 1) :=
      (le_maxShortenDim_iff C (by omega)).mpr ⟨S', hS'card, by omega⟩
    omega
  omega

private lemma mem_ghwFinset_iff_maxShortenDim_lt [Fintype ι] (C : LinearCode F ι) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ Fintype.card ι) :
    m ∈ ghwFinset C ↔ maxShortenDim C (m - 1) < maxShortenDim C m := by
  constructor
  · intro hmem
    rcases mem_ghwFinset.mp hmem with ⟨r, hr1, hrk, hd⟩
    have hle := (generalizedHammingWeight_le_iff_le_maxShortenDim C hrk hm).mp (by omega)
    have hnle : ¬ r ≤ maxShortenDim C (m - 1) := fun hbad ↦ by
      have hm1_le := (generalizedHammingWeight_le_iff_le_maxShortenDim C hrk (by omega)).mpr hbad
      omega
    omega
  · intro hlt
    have hr1 : 1 ≤ maxShortenDim C m := by omega
    have hrk : maxShortenDim C m ≤ Module.finrank F C := maxShortenDim_le_finrank C hm
    have hstep := maxShortenDim_le_succ_step C hm1 hm
    have hdr_le := (generalizedHammingWeight_le_iff_le_maxShortenDim C hrk hm).mpr le_rfl
    have hdr_gt : ¬ generalizedHammingWeight C (maxShortenDim C m) ≤ m - 1 := fun hbad ↦ by
      have hr_le := (generalizedHammingWeight_le_iff_le_maxShortenDim C hrk (by omega)).mp hbad
      omega
    exact mem_ghwFinset.mpr ⟨maxShortenDim C m, hr1, hrk, by omega⟩

private lemma maxShortenDim_duality [Fintype ι] (C : LinearCode F ι) {s : ℕ}
    (hs : s ≤ Fintype.card ι) :
    maxShortenDim C s + (Fintype.card ι - s) =
      Module.finrank F C + maxShortenDim (Submodule.euclideanDual C) (Fintype.card ι - s) := by
  have hs' : Fintype.card ι - s ≤ Fintype.card ι := Nat.sub_le _ _
  have hpoint : ∀ S : Set ι, S.ncard = s →
      Module.finrank F (shorten C S) + (Fintype.card ι - s) =
        Module.finrank F C + Module.finrank F (shorten (Submodule.euclideanDual C) Sᶜ) := by
    intro S hScard
    classical
    have hrn := finrank_shorten_add_finrank_puncture_compl C S
    have hdual := Submodule.finrank_add_finrank_euclideanDual (puncture C Sᶜ)
    rw [euclideanDual_puncture Sᶜ C] at hdual
    have hsum := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card] at hsum
    have hc : Sᶜ.ncard = Fintype.card ↥Sᶜ := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  apply le_antisymm
  · rcases (le_maxShortenDim_iff C hs).mp le_rfl with ⟨S, hScard, hle⟩
    have hsum := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card] at hsum
    have hSc : Sᶜ.ncard = Fintype.card ι - s := by omega
    have hdual_le : Module.finrank F (shorten (Submodule.euclideanDual C) Sᶜ) ≤
        maxShortenDim (Submodule.euclideanDual C) (Fintype.card ι - s) := by
      by_contra hbad
      push Not at hbad
      have hex : maxShortenDim (Submodule.euclideanDual C) (Fintype.card ι - s) + 1 ≤
          maxShortenDim (Submodule.euclideanDual C) (Fintype.card ι - s) :=
        (le_maxShortenDim_iff (Submodule.euclideanDual C) hs').mpr ⟨Sᶜ, hSc, by omega⟩
      omega
    have hp := hpoint S hScard
    omega
  · rcases (le_maxShortenDim_iff (Submodule.euclideanDual C) hs').mp le_rfl with ⟨T, hTcard, hle⟩
    have hsum := Set.ncard_add_ncard_compl T
    rw [Nat.card_eq_fintype_card] at hsum
    have hTc : Tᶜ.ncard = s := by omega
    have hprim_le : Module.finrank F (shorten C Tᶜ) ≤ maxShortenDim C s := by
      by_contra hbad
      push Not at hbad
      have hex : maxShortenDim C s + 1 ≤ maxShortenDim C s :=
        (le_maxShortenDim_iff C hs).mpr ⟨Tᶜ, hTc, by omega⟩
      omega
    have hp := hpoint Tᶜ hTc
    rw [compl_compl] at hp
    omega

/-- **Wei's Generalized Hamming Weight Duality Relation** (`Finset` form):
$\{d_i(C) : 1 \le i \le k\} = [n] \setminus \{n + 1 - d_j(C^{\perp}) : 1 \le j \le n - k\}$. -/
theorem ghwFinset_eq_sdiff_image_euclideanDual [Fintype ι] (C : LinearCode F ι) :
    ghwFinset C =
      Finset.Icc 1 (Fintype.card ι) \
        (ghwFinset (Submodule.euclideanDual C)).image (fun d ↦ Fintype.card ι + 1 - d) := by
  ext m
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_image]
  constructor
  · intro hm
    have hm_icc := Finset.mem_Icc.mp (ghwFinset_subset_Icc C hm)
    refine ⟨hm_icc, ?_⟩
    rintro ⟨d, hd_mem, hdm⟩
    have hd_icc := Finset.mem_Icc.mp (ghwFinset_subset_Icc (Submodule.euclideanDual C) hd_mem)
    have hm_lt := (mem_ghwFinset_iff_maxShortenDim_lt C hm_icc.1 hm_icc.2).mp hm
    have hd_lt := (mem_ghwFinset_iff_maxShortenDim_lt (Submodule.euclideanDual C)
      hd_icc.1 hd_icc.2).mp hd_mem
    have hdual1 := maxShortenDim_duality C hm_icc.2
    have hdual0 := maxShortenDim_duality C (by omega : m - 1 ≤ Fintype.card ι)
    have hsub1 : Fintype.card ι - (m - 1) = d := by omega
    have hsub2 : Fintype.card ι - m = d - 1 := by omega
    rw [hsub1] at hdual0
    rw [hsub2] at hdual1
    omega
  · rintro ⟨⟨hm1, hmn⟩, hnot⟩
    rw [mem_ghwFinset_iff_maxShortenDim_lt C hm1 hmn]
    have hmono := maxShortenDim_mono_step C hm1 hmn
    have hdual1 := maxShortenDim_duality C hmn
    have hdual0 := maxShortenDim_duality C (by omega : m - 1 ≤ Fintype.card ι)
    have hd1 : 1 ≤ Fintype.card ι + 1 - m := by omega
    have hdn : Fintype.card ι + 1 - m ≤ Fintype.card ι := by omega
    have hd_not : Fintype.card ι + 1 - m ∉ ghwFinset (Submodule.euclideanDual C) := fun hd_in ↦
      hnot ⟨Fintype.card ι + 1 - m, hd_in, by omega⟩
    have hd_nlt := mt (mem_ghwFinset_iff_maxShortenDim_lt (Submodule.euclideanDual C) hd1 hdn).mpr
      hd_not
    have hd_mono := maxShortenDim_mono_step (Submodule.euclideanDual C) hd1 hdn
    have hsub1 : Fintype.card ι - (m - 1) = Fintype.card ι + 1 - m := by omega
    have hsub2 : Fintype.card ι - m = Fintype.card ι + 1 - m - 1 := by omega
    rw [hsub1] at hdual0
    rw [hsub2] at hdual1
    omega

/-- **Wei's Generalized Hamming Weight Duality Relation** (`Set` form):
$\{d_i(C) : 1 \le i \le k\} = [n] \setminus \{n + 1 - d_j(C^{\perp}) : 1 \le j \le n - k\}$. -/
theorem ghwSet_eq_Icc_diff_image_euclideanDual [Fintype ι] (C : LinearCode F ι) :
    ghwSet C =
      Set.Icc 1 (Fintype.card ι) \
        ((fun d ↦ Fintype.card ι + 1 - d) '' ghwSet (Submodule.euclideanDual C)) := by
  ext m
  simp [ghwSet_def, ghwFinset_eq_sdiff_image_euclideanDual C]

/-- `ghwFinset C` is the image of `gapFinset (euclideanDual C)` under $g \mapsto n + 1 - g$. -/
theorem ghwFinset_eq_image_gapFinset_euclideanDual [Fintype ι] (C : LinearCode F ι) :
    ghwFinset C =
      (gapFinset (Submodule.euclideanDual C)).image (fun g ↦ Fintype.card ι + 1 - g) := by
  rw [ghwFinset_eq_sdiff_image_euclideanDual C, gapFinset_def]
  ext m
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hm1, hmn⟩, hnot⟩
    refine ⟨Fintype.card ι + 1 - m, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    exact fun hmem ↦ hnot ⟨Fintype.card ι + 1 - m, hmem, by omega⟩
  · rintro ⟨g, ⟨⟨hg1, hgn⟩, hgnot⟩, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rintro ⟨d, hd, hdeq⟩
    have hdicc := Finset.mem_Icc.mp (ghwFinset_subset_Icc (Submodule.euclideanDual C) hd)
    exact hgnot ((by omega : d = g) ▸ hd)

/-- Exact identity relating $d_i(C)$ to the $(k - i + 1)$-th dual gap number:
$d_i(C) + g^{\perp}_{k - i + 1} = n + 1$ for $1 \le i \le k$. -/
theorem generalizedHammingWeight_add_gapNumber_euclideanDual [Fintype ι] (C : LinearCode F ι)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank F C) :
    generalizedHammingWeight C i +
      gapNumber (Submodule.euclideanDual C) (Module.finrank F C - i + 1) =
        Fintype.card ι + 1 := by
  have hk_dual : Fintype.card ι - Module.finrank F (Submodule.euclideanDual C) =
      Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    omega
  have hcard_ghw : (ghwFinset C).card = Module.finrank F C := card_ghwFinset C
  let f₁ : Fin (Module.finrank F C) → ℕ := fun idx ↦ generalizedHammingWeight C (idx.val + 1)
  let f₂ : Fin (Module.finrank F C) → ℕ := fun idx ↦
    Fintype.card ι + 1 - gapNumber (Submodule.euclideanDual C) (Module.finrank F C - idx.val)
  have hf₁_mono : StrictMono f₁ := fun a b hab ↦
    generalizedHammingWeight_strictMonoOn C (by simp [hab]) (by omega)
  have hf₂_mono : StrictMono f₂ := by
    intro a b hab
    have hlt : Module.finrank F C - b.val < Module.finrank F C - a.val := by omega
    have hgap_lt := gapNumber_strictMonoOn (Submodule.euclideanDual C) (by omega) hlt (by omega)
    have hb_le := (mem_gapFinset.mp (gapNumber_mem_gapFinset (Submodule.euclideanDual C)
      (by omega : 1 ≤ Module.finrank F C - b.val) (by omega))).2.1
    have ha_le := (mem_gapFinset.mp (gapNumber_mem_gapFinset (Submodule.euclideanDual C)
      (by omega : 1 ≤ Module.finrank F C - a.val) (by omega))).2.1
    dsimp only [f₂]
    omega
  have hf₁_mem : ∀ idx, f₁ idx ∈ ghwFinset C := fun idx ↦
    mem_ghwFinset.mpr ⟨idx.val + 1, by omega, by omega, rfl⟩
  have hf₂_mem : ∀ idx, f₂ idx ∈ ghwFinset C := fun idx ↦ by
    rw [ghwFinset_eq_image_gapFinset_euclideanDual]
    exact Finset.mem_image.mpr ⟨gapNumber (Submodule.euclideanDual C)
      (Module.finrank F C - idx.val),
      gapNumber_mem_gapFinset (Submodule.euclideanDual C) (by omega) (by omega), rfl⟩
  have heq₁ := Finset.orderEmbOfFin_unique hcard_ghw hf₁_mem hf₁_mono
  have heq₂ := Finset.orderEmbOfFin_unique hcard_ghw hf₂_mem hf₂_mono
  have hfun : f₁ ⟨i - 1, by omega⟩ = f₂ ⟨i - 1, by omega⟩ := by rw [heq₁, heq₂]
  dsimp only [f₁, f₂] at hfun
  have hi_eq : i - 1 + 1 = i := by omega
  have hk_eq : Module.finrank F C - (i - 1) = Module.finrank F C - i + 1 := by omega
  rw [hi_eq, hk_eq] at hfun
  have hgap_le := (mem_gapFinset.mp (gapNumber_mem_gapFinset (Submodule.euclideanDual C)
    (by omega : 1 ≤ Module.finrank F C - i + 1) (by omega))).2.1
  omega

/-- Subtracted form of the GHW–dual-gap identity:
$d_i(C) = (n + 1) - g^{\perp}_{k - i + 1}$ for $1 \le i \le k$. -/
theorem generalizedHammingWeight_eq_sub_gapNumber_euclideanDual [Fintype ι] (C : LinearCode F ι)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank F C) :
    generalizedHammingWeight C i =
      Fintype.card ι + 1 -
        gapNumber (Submodule.euclideanDual C) (Module.finrank F C - i + 1) := by
  have h := generalizedHammingWeight_add_gapNumber_euclideanDual C hi1 hi
  omega

/-- Minimum distance in terms of the largest gap $g^{\perp}_k$ of the dual code:
$d_{\min}(C) = (n + 1) - g^{\perp}_k$ for any nonzero linear code $C$. -/
theorem hammingMinDist_eq_sub_largest_gapNumber_euclideanDual [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    (C : Set (ι → F)).hammingMinDist =
      Fintype.card ι + 1 - gapNumber (Submodule.euclideanDual C) (Module.finrank F C) := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have h1 := generalizedHammingWeight_eq_sub_gapNumber_euclideanDual C le_rfl hk1
  rw [generalizedHammingWeight_one_eq_hammingMinDist hC] at h1
  have hsub : Module.finrank F C - 1 + 1 = Module.finrank F C := by omega
  rwa [hsub] at h1

/-- Additive form $d_{\min}(C) + g^{\perp}_k = n + 1$ for any nonzero linear code $C$. -/
theorem hammingMinDist_add_largest_gapNumber_euclideanDual [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    (C : Set (ι → F)).hammingMinDist +
      gapNumber (Submodule.euclideanDual C) (Module.finrank F C) =
        Fintype.card ι + 1 := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have h1 := generalizedHammingWeight_add_gapNumber_euclideanDual C le_rfl hk1
  rw [generalizedHammingWeight_one_eq_hammingMinDist hC] at h1
  have hsub : Module.finrank F C - 1 + 1 = Module.finrank F C := by omega
  rwa [hsub] at h1

/-- If $d_r(D) = s$ ($1 \le r \le \mathrm{finrank}_F(D)$), then the number of gap numbers of $D$
at most $s$ equals $s - r$. -/
theorem card_filter_gapFinset_le_of_generalizedHammingWeight_eq [Fintype ι] (D : LinearCode F ι)
    {r s : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F D)
    (hs : generalizedHammingWeight D r = s) :
    ((gapFinset D).filter (· ≤ s)).card = s - r := by
  have hs_le : s ≤ Fintype.card ι := hs ▸ generalizedHammingWeight_le_card D hr
  have hghw_filter : (ghwFinset D).filter (· ≤ s) =
      (Finset.Icc 1 r).image (generalizedHammingWeight D) := by
    ext d
    simp only [Finset.mem_filter, mem_ghwFinset, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨i, hi1, hik, rfl⟩, hle⟩
      refine ⟨i, ⟨hi1, ?_⟩, rfl⟩
      by_contra hgt
      have hlt := generalizedHammingWeight_strictMonoOn D (by omega : r < i) hik
      omega
    · rintro ⟨i, ⟨hi1, hir⟩, rfl⟩
      refine ⟨⟨i, hi1, hir.trans hr, rfl⟩, ?_⟩
      rcases eq_or_lt_of_le hir with rfl | hlt
      · omega
      · exact (generalizedHammingWeight_strictMonoOn D hlt hr).le.trans (by omega)
  have hcard_ghw : ((ghwFinset D).filter (· ≤ s)).card = r := by
    rw [hghw_filter, Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (generalizedHammingWeight_strictMonoOn D hlt (hj.2.trans hr)).ne
      · rfl
      · exact absurd hij (generalizedHammingWeight_strictMonoOn D hgt (hi.2.trans hr)).ne'
  have hpart : (gapFinset D).filter (· ≤ s) =
      Finset.Icc 1 s \ ((ghwFinset D).filter (· ≤ s)) := by
    ext x
    simp only [Finset.mem_filter, mem_gapFinset, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hx1, _, hnot⟩, hxs⟩
      exact ⟨⟨hx1, hxs⟩, fun h ↦ hnot h.1⟩
    · rintro ⟨⟨hx1, hxs⟩, hnot⟩
      exact ⟨⟨hx1, hxs.trans hs_le, fun hx_in ↦ hnot ⟨hx_in, hxs⟩⟩, hxs⟩
  have hsub : (ghwFinset D).filter (· ≤ s) ⊆ Finset.Icc 1 s := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (ghwFinset_subset_Icc D hx.1)).1, hx.2⟩
  rw [hpart, Finset.card_sdiff_of_subset hsub, hcard_ghw]
  simp

/-- Key GHW-to-largest-gap lower bound: if $1 \le m \le \mathrm{finrank}_F(C^{\perp})$ and
$d_m(C^{\perp}) \le m + b$ with $b < k = \mathrm{finrank}_F(C)$, then the largest dual gap
$g_k(C^{\perp})$ satisfies $k + m \le g_k(C^{\perp})$. -/
theorem largest_gapNumber_ge_of_generalizedHammingWeight_euclideanDual_le [Fintype ι]
    {C : LinearCode F ι} {m b : ℕ} (hC : C ≠ ⊥)
    (hm1 : 1 ≤ m) (hm : m ≤ Module.finrank F (Submodule.euclideanDual C))
    (hd_le : generalizedHammingWeight (Submodule.euclideanDual C) m ≤ m + b)
    (hb : b < Module.finrank F C) :
    Module.finrank F C + m ≤ gapNumber (Submodule.euclideanDual C) (Module.finrank F C) := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hk_dual : Fintype.card ι - Module.finrank F (Submodule.euclideanDual C) =
      Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    omega
  have hm_le_s := le_generalizedHammingWeight_self (Submodule.euclideanDual C) hm
  have hs_filter := card_filter_gapFinset_le_of_generalizedHammingWeight_eq
    (Submodule.euclideanDual C) hm1 hm rfl
  let idx₀ : ℕ := generalizedHammingWeight (Submodule.euclideanDual C) m - m + 1
  have hidx₀_def : idx₀ = generalizedHammingWeight (Submodule.euclideanDual C) m - m + 1 := rfl
  have hidx₀_le : idx₀ ≤ Module.finrank F C := by omega
  have hs_lt_gap : generalizedHammingWeight (Submodule.euclideanDual C) m <
      gapNumber (Submodule.euclideanDual C) idx₀ := by
    by_contra hle
    push Not at hle
    have hsub : (Finset.Icc 1 idx₀).image (gapNumber (Submodule.euclideanDual C)) ⊆
        (gapFinset (Submodule.euclideanDual C)).filter
          (· ≤ generalizedHammingWeight (Submodule.euclideanDual C) m) := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      refine Finset.mem_filter.mpr
        ⟨gapNumber_mem_gapFinset (Submodule.euclideanDual C) hj.1 (by omega), ?_⟩
      rcases eq_or_lt_of_le hj.2 with rfl | hlt
      · exact hle
      · exact (gapNumber_strictMonoOn (Submodule.euclideanDual C) hj.1 hlt (by omega)).le.trans hle
    have hcard_le := Finset.card_le_card hsub
    rw [hs_filter, Finset.card_image_of_injOn] at hcard_le
    · simp only [Nat.card_Icc] at hcard_le
      omega
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact absurd hxy (gapNumber_strictMonoOn (Submodule.euclideanDual C)
          hx.1 hlt (by omega)).ne
      · rfl
      · exact absurd hxy (gapNumber_strictMonoOn (Submodule.euclideanDual C)
          hy.1 hgt (by omega)).ne'
  suffices ∀ t : ℕ, idx₀ + t ≤ Module.finrank F C →
      generalizedHammingWeight (Submodule.euclideanDual C) m + 1 + t ≤
        gapNumber (Submodule.euclideanDual C) (idx₀ + t) by
    have hfin := this (Module.finrank F C - idx₀) (by omega)
    have heq : idx₀ + (Module.finrank F C - idx₀) = Module.finrank F C := by omega
    rw [heq] at hfin
    omega
  intro t ht
  induction t with
  | zero =>
    simp only [add_zero]
    omega
  | succ t ih =>
    have hprev := ih (by omega)
    have hlt := gapNumber_strictMonoOn (Submodule.euclideanDual C) (by omega)
      (by omega : idx₀ + t < idx₀ + (t + 1)) (by omega)
    omega

/-! ### Non-vacuity and non-tautology witnesses -/

local instance instFactPrimeTwoGHW : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Nontrivial witness on `Fin 3 → ZMod 2`: the `[3, 1, 3]` binary repetition code has
$d_1(C) = 3$ and $g_1(C^{\perp}) = 1$, while its dual `[3, 2, 2]` parity-check code has
$d_1(C^{\perp}) = 2 \neq 3$. -/
theorem generalizedHammingWeight_repetitionCode_fin_three_witness :
    generalizedHammingWeight (repetitionCode (ZMod 2) (Fin 3)) 1 = 3 ∧
      gapNumber (Submodule.euclideanDual (repetitionCode (ZMod 2) (Fin 3))) 1 = 1 ∧
      generalizedHammingWeight
        (Submodule.euclideanDual (repetitionCode (ZMod 2) (Fin 3))) 1 ≠ 3 := by
  have hMDS : IsMDS (repetitionCode (ZMod 2) (Fin 3)) := isMDS_repetitionCode
  have hfin : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 3)) = 1 := by
    rcases (isMDS_def _).mp hMDS with ⟨_, hsing⟩
    have hd : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
      simp
    rw [hd, Fintype.card_fin] at hsing
    omega
  have hd1 : generalizedHammingWeight (repetitionCode (ZMod 2) (Fin 3)) 1 = 3 := by
    simpa [hfin] using generalizedHammingWeight_eq_of_isMDS hMDS le_rfl (by omega)
  have hgap := generalizedHammingWeight_add_gapNumber_euclideanDual
    (repetitionCode (ZMod 2) (Fin 3)) le_rfl (by omega : 1 ≤ Module.finrank _ _)
  simp only [hfin, Fintype.card_fin, hd1, Nat.sub_self, zero_add] at hgap
  have hspc : Submodule.euclideanDual (repetitionCode (ZMod 2) (Fin 3)) =
      singleParityCheckCode (ZMod 2) (Fin 3) :=
    euclideanDual_repetitionCode (R := ZMod 2) (ι := Fin 3)
  have hspc_mds : IsMDS (singleParityCheckCode (ZMod 2) (Fin 3)) :=
    isMDS_singleParityCheckCode (by decide)
  have hspc_dist :
      (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 :=
    hammingMinDist_singleParityCheckCode (by decide)
  have hd1_dual : generalizedHammingWeight
      (Submodule.euclideanDual (repetitionCode (ZMod 2) (Fin 3))) 1 = 2 := by
    rw [hspc, generalizedHammingWeight_one_eq_hammingMinDist ((isMDS_def _).mp hspc_mds).1,
      hspc_dist]
  exact ⟨hd1, by omega, by omega⟩

end WeiDuality

end TauCeti
