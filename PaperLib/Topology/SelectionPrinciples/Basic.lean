module

public import PaperLib.Topology.SelectionPrinciples.Covers
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.InductiveDimension.Classes

import Mathlib.Data.Nat.Pairing

/-!
# Topological Selection Principles and Core Covering Reductions

Selection principles $S_1$, $S_{\mathrm{fin}}$, $U_{\mathrm{fin}}$, $U_{\mathrm{fin}}^*$ (with
guarded and sequence variants), `finMinFun`, core covering reductions for $\mathcal{O}$, $\Lambda$,
$\Omega$, $\Gamma$, and the punctured $\beta\mathbb{N}$ separation.

## Main declarations

- `Topology.finMinFun`, `Topology.HasSingleSelection`, `Topology.HasFinSelection`,
  `Topology.HasUnionFinSelection`, `Topology.HasMinFinSelection`,
  `Topology.HasMinFinOrZeroSelection`, `Topology.HasAbsMinFinOrUnifSelection`,
  `Topology.HasSeqSingleSelection`, `Topology.HasSeqFinSelection`,
  `Topology.HasSeqMinFinSelection`, `Topology.HasSeqAbsMinFinOrUnifSelection`.
- `Topology.hasSingleSelection_properCoversIn_iff_largeCoversIn`,
  `Topology.hasFinSelection_properCoversIn_iff_largeCoversIn`,
  `Topology.hasUnionFinSelection_properCoversIn_iff_largeCoversIn`,
  `Topology.hasSingleSelection_omegaCoversIn_gamma_iff_eventually_mem`,
  `Topology.hasFinSelection_omegaCoversIn_gamma_iff_eventually_mem`,
  `Topology.hasUnionFinSelection_omegaCoversIn_gamma_iff_eventually_mem`,
  `Topology.hasFinSelection_omegaCoversIn_gamma_iff_hasSingleSelection`,
  `Topology.hasFinSelection_gammaCoversIn_proper_iff_hasUnionFinSelection`,
  `Topology.hasUnionFinSelection_properCoversIn_iff_omegaCoversIn`,
  `Topology.hasUnionFinSelection_countable_properCoversIn_iff_gammaCoversIn`.
- `Topology.CountablyCompactSpace.hasUnionFinSelection_gammaOpenCovers_gamma`,
  `Topology.not_hasUnionFinSelection_properOpenCovers_of_not_compactSpace`,
  `Topology.PuncturedUltrafilterNat`,
  `Topology.exists_infinite_t2_zeroDim_gamma_not_omega_unionFinSelection`.
-/

public section
namespace Topology

/-! ### Finite-minimum functional -/
section FinMinFun
variable {X : Type*}

/-- Pointwise finite minimum of $H \subseteq \mathbb{R}^X$: $\min \{f(x) \mid f \in H\}$ when $H$
is finite and nonempty, and $1$ otherwise. -/
noncomputable def finMinFun (H : Set (X → ℝ)) (x : X) : ℝ := by
  classical exact if H.Finite ∧ H.Nonempty then sInf ((fun f ↦ f x) '' H) else 1

theorem finMinFun_def (H : Set (X → ℝ)) (x : X) : finMinFun H x = by
    classical exact if H.Finite ∧ H.Nonempty then sInf ((fun f ↦ f x) '' H) else 1 := by rfl

/-- Evaluation of `finMinFun` on a finite nonempty family of real functions. -/
theorem finMinFun_of_finite_nonempty {H : Set (X → ℝ)} (hfin : H.Finite) (hne : H.Nonempty)
    (x : X) : finMinFun H x = sInf ((fun f ↦ f x) '' H) := by
  classical simp [finMinFun_def, hfin, hne]

@[simp, grind =] theorem finMinFun_empty (x : X) : finMinFun (∅ : Set (X → ℝ)) x = 1 := by
  classical simp [finMinFun_def]

@[simp, grind =] theorem finMinFun_singleton (f : X → ℝ) (x : X) :
    finMinFun ({f} : Set (X → ℝ)) x = f x := by
  rw [finMinFun_of_finite_nonempty (Set.finite_singleton f) (Set.singleton_nonempty f)]; simp

/-- Functional equality `finMinFun {f} = f`. -/
theorem finMinFun_singleton_eq (f : X → ℝ) : finMinFun ({f} : Set (X → ℝ)) = f :=
  funext (finMinFun_singleton f)

theorem le_finMinFun_iff {H : Set (X → ℝ)} (hfin : H.Finite) (hne : H.Nonempty) {x : X} {c : ℝ} :
    c ≤ finMinFun H x ↔ ∀ f ∈ H, c ≤ f x := by
  rw [finMinFun_of_finite_nonempty hfin hne, le_csInf_iff (hfin.image _).bddBelow (hne.image _)]
  simp

/-- For a finite family $H$, `finMinFun H x ≤ f x` for every $f \in H$. -/
theorem finMinFun_le_of_mem {H : Set (X → ℝ)} (hfin : H.Finite) {f : X → ℝ} (hf : f ∈ H) (x : X) :
    finMinFun H x ≤ f x := (le_finMinFun_iff hfin ⟨f, hf⟩).mp le_rfl f hf

/-- On a finite nonempty family $H$, `finMinFun H x` is attained by some $f \in H$. -/
theorem exists_finMinFun_eq {H : Set (X → ℝ)} (hfin : H.Finite) (hne : H.Nonempty) (x : X) :
    ∃ f ∈ H, finMinFun H x = f x := by
  classical
  let S := (hfin.image fun f ↦ f x).toFinset
  have hSne : S.Nonempty := (hfin.image _).toFinset_nonempty.mpr (hne.image _)
  have hleast : IsLeast ((fun f ↦ f x) '' H) (S.min' hSne) :=
    ⟨(hfin.image _).mem_toFinset.mp (S.min'_mem hSne),
      fun _ hy ↦ S.min'_le _ ((hfin.image _).mem_toFinset.mpr hy)⟩
  obtain ⟨f, hf, hfx⟩ := hleast.1
  exact ⟨f, hf, by rw [finMinFun_of_finite_nonempty hfin hne, hleast.csInf_eq]; exact hfx.symm⟩

theorem lt_finMinFun_iff {H : Set (X → ℝ)} (hfin : H.Finite) (hne : H.Nonempty) {x : X} {c : ℝ} :
    c < finMinFun H x ↔ ∀ f ∈ H, c < f x :=
  ⟨fun hc _ hf ↦ lt_of_lt_of_le hc (finMinFun_le_of_mem hfin hf x), fun hall ↦
    let ⟨f, hf, heq⟩ := exists_finMinFun_eq hfin hne x; heq ▸ hall f hf⟩

theorem finMinFun_lt_iff {H : Set (X → ℝ)} (hfin : H.Finite) (hne : H.Nonempty) {x : X} {c : ℝ} :
    finMinFun H x < c ↔ ∃ f ∈ H, f x < c := by
  rw [finMinFun_of_finite_nonempty hfin hne, csInf_lt_iff (hfin.image _).bddBelow (hne.image _)]
  simp

theorem finMinFun_le_iff {H : Set (X → ℝ)} (hfin : H.Finite) (hne : H.Nonempty) {x : X} {c : ℝ} :
    finMinFun H x ≤ c ↔ ∃ f ∈ H, f x ≤ c :=
  ⟨fun hc ↦ let ⟨f, hf, heq⟩ := exists_finMinFun_eq hfin hne x; ⟨f, hf, heq ▸ hc⟩,
    fun ⟨_, hf, hfc⟩ ↦ (finMinFun_le_of_mem hfin hf x).trans hfc⟩

/-- If every function in $H$ is nonnegative, then `finMinFun H` is nonnegative everywhere. -/
theorem finMinFun_nonneg {H : Set (X → ℝ)} (hH : ∀ f ∈ H, ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ finMinFun H x := by
  classical
  by_cases h : H.Finite ∧ H.Nonempty
  · exact (le_finMinFun_iff h.1 h.2).mpr fun f hf ↦ hH f hf x
  · simp [finMinFun_def, h]

/-- `finMinFun` turns unions of finite nonempty families into pointwise minima. -/
theorem finMinFun_union {H₁ H₂ : Set (X → ℝ)} (h₁ : H₁.Finite) (hne₁ : H₁.Nonempty)
    (h₂ : H₂.Finite) (hne₂ : H₂.Nonempty) (x : X) :
    finMinFun (H₁ ∪ H₂) x = min (finMinFun H₁ x) (finMinFun H₂ x) := by
  rw [finMinFun_of_finite_nonempty (h₁.union h₂) (hne₁.mono Set.subset_union_left),
    finMinFun_of_finite_nonempty h₁ hne₁, finMinFun_of_finite_nonempty h₂ hne₂, Set.image_union]
  exact csInf_union (h₁.image _).bddBelow (hne₁.image _) (h₂.image _).bddBelow (hne₂.image _)

/-- `finMinFun` is antitone with respect to inclusion among finite nonempty families. -/
theorem finMinFun_anti {H₁ H₂ : Set (X → ℝ)} (h₂ : H₂.Finite) (hne₁ : H₁.Nonempty)
    (hsub : H₁ ⊆ H₂) (x : X) : finMinFun H₂ x ≤ finMinFun H₁ x :=
  (le_finMinFun_iff (h₂.subset hsub) hne₁).mpr fun _ hf ↦ finMinFun_le_of_mem h₂ (hsub hf) x
end FinMinFun

/-! ### Selection principles -/
section SelectionPrinciples
section SetFamilies
variable {Y : Type*} {ℱ ℱ' 𝒢 𝒢' : Set (Set Y)}

/-- Selection principle $S_1(\mathcal{F}, \mathcal{G})$. -/
def HasSingleSelection (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∀ U : ℕ → Set Y, (∀ n, U n ∈ ℱ) → ∃ u : ℕ → Y, (∀ n, u n ∈ U n) ∧ Set.range u ∈ 𝒢

theorem hasSingleSelection_def (ℱ 𝒢 : Set (Set Y)) : HasSingleSelection ℱ 𝒢 =
    (∀ U : ℕ → Set Y, (∀ n, U n ∈ ℱ) → ∃ u : ℕ → Y, (∀ n, u n ∈ U n) ∧ Set.range u ∈ 𝒢) := by rfl

@[simp, grind =] theorem hasSingleSelection_iff : HasSingleSelection ℱ 𝒢 ↔
    ∀ U : ℕ → Set Y, (∀ n, U n ∈ ℱ) → ∃ u : ℕ → Y, (∀ n, u n ∈ U n) ∧ Set.range u ∈ 𝒢 := by rfl

theorem HasSingleSelection.mono (h : HasSingleSelection ℱ 𝒢) (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') :
    HasSingleSelection ℱ' 𝒢' := fun U hU ↦ let ⟨u, hu, hr⟩ := h U fun n ↦ hℱ (hU n); ⟨u, hu, h𝒢 hr⟩

/-- Selection principle $S_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
def HasFinSelection (ℱ 𝒢 : Set (Set Y)) : Prop := ∀ U : ℕ → Set Y,
  (∀ n, U n ∈ ℱ) → ∃ V : ℕ → Set Y, (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧ (⋃ n, V n) ∈ 𝒢

theorem hasFinSelection_def (ℱ 𝒢 : Set (Set Y)) : HasFinSelection ℱ 𝒢 = (∀ U : ℕ → Set Y,
    (∀ n, U n ∈ ℱ) → ∃ V : ℕ → Set Y, (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧ (⋃ n, V n) ∈ 𝒢) := by rfl

@[simp, grind =] theorem hasFinSelection_iff : HasFinSelection ℱ 𝒢 ↔ ∀ U : ℕ → Set Y,
    (∀ n, U n ∈ ℱ) → ∃ V : ℕ → Set Y, (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧ (⋃ n, V n) ∈ 𝒢 := by rfl

theorem HasFinSelection.mono (h : HasFinSelection ℱ 𝒢) (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') :
    HasFinSelection ℱ' 𝒢' := fun U hU ↦ let ⟨V, hV, hun⟩ := h U fun n ↦ hℱ (hU n); ⟨V, hV, h𝒢 hun⟩

/-- Sequence selection principle $S_1(\mathcal{F}_{\mathrm{cnt}}, \mathcal{G}_{\mathrm{cnt}})$. -/
def HasSeqSingleSelection (ℱ 𝒢 : Set (Set Y)) : Prop :=
  HasSingleSelection (countableSubfamilies ℱ) (countableSubfamilies 𝒢)

theorem hasSeqSingleSelection_def (ℱ 𝒢 : Set (Set Y)) : HasSeqSingleSelection ℱ 𝒢 =
    HasSingleSelection (countableSubfamilies ℱ) (countableSubfamilies 𝒢) := by rfl

theorem hasSeqSingleSelection_iff :
    HasSeqSingleSelection ℱ 𝒢 ↔ HasSingleSelection (countableSubfamilies ℱ) 𝒢 :=
  ⟨fun h ↦ h.mono Set.Subset.rfl (countableSubfamilies_subset 𝒢), fun h U hU ↦
    let ⟨u, hu, hr⟩ := h U hU
    ⟨u, hu, mem_countableSubfamilies_iff.mpr ⟨hr, Set.countable_range u⟩⟩⟩

theorem HasSeqSingleSelection.mono (h : HasSeqSingleSelection ℱ 𝒢) (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') :
    HasSeqSingleSelection ℱ' 𝒢' :=
  HasSingleSelection.mono h (countableSubfamilies_mono hℱ) (countableSubfamilies_mono h𝒢)

/-- Sequence selection principle $S_{\mathrm{fin}}$ on countable subfamilies. -/
def HasSeqFinSelection (ℱ 𝒢 : Set (Set Y)) : Prop :=
  HasFinSelection (countableSubfamilies ℱ) (countableSubfamilies 𝒢)

theorem hasSeqFinSelection_def (ℱ 𝒢 : Set (Set Y)) : HasSeqFinSelection ℱ 𝒢 =
    HasFinSelection (countableSubfamilies ℱ) (countableSubfamilies 𝒢) := by rfl

theorem hasSeqFinSelection_iff :
    HasSeqFinSelection ℱ 𝒢 ↔ HasFinSelection (countableSubfamilies ℱ) 𝒢 :=
  ⟨fun h ↦ h.mono Set.Subset.rfl (countableSubfamilies_subset 𝒢), fun h U hU ↦
    let ⟨V, hV, hun⟩ := h U hU
    ⟨V, hV, mem_countableSubfamilies_iff.mpr
      ⟨hun, Set.countable_iUnion fun n ↦ (hV n).2.countable⟩⟩⟩

theorem HasSeqFinSelection.mono (h : HasSeqFinSelection ℱ 𝒢) (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') :
    HasSeqFinSelection ℱ' 𝒢' :=
  HasFinSelection.mono h (countableSubfamilies_mono hℱ) (countableSubfamilies_mono h𝒢)

/-- $S_1(\mathcal{F}, \mathcal{G})$ implies $S_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
theorem HasSingleSelection.hasFinSelection (h : HasSingleSelection ℱ 𝒢) : HasFinSelection ℱ 𝒢 :=
  fun U hU ↦ let ⟨u, hu, hr⟩ := h U hU
    ⟨fun n ↦ {u n}, fun n ↦ ⟨Set.singleton_subset_iff.mpr (hu n), Set.finite_singleton _⟩,
      by simpa [Set.iUnion_singleton_eq_range] using hr⟩

/-- $S_1(\mathcal{F}, \mathcal{G})$ implies its sequence variant. -/
theorem HasSingleSelection.hasSeqSingleSelection (h : HasSingleSelection ℱ 𝒢) :
    HasSeqSingleSelection ℱ 𝒢 :=
  hasSeqSingleSelection_iff.mpr (h.mono (countableSubfamilies_subset ℱ) Set.Subset.rfl)

/-- $S_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$ implies its sequence variant. -/
theorem HasFinSelection.hasSeqFinSelection (h : HasFinSelection ℱ 𝒢) : HasSeqFinSelection ℱ 𝒢 :=
  hasSeqFinSelection_iff.mpr (h.mono (countableSubfamilies_subset ℱ) Set.Subset.rfl)
end SetFamilies

section CoverAndFunctionFamilies
variable {X : Type*} {ℱ ℱ' 𝒢 𝒢' : Set (Set (Set X))} {ℋ ℋ' 𝒦 𝒦' : Set (Set (X → ℝ))}

/-- Selection principle $U_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
def HasUnionFinSelection (ℱ 𝒢 : Set (Set (Set X))) : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ ℱ) → ∃ V : ℕ → Set (Set X),
    (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧ (Set.range (fun n ↦ ⋃₀ V n) ∈ 𝒢 ∨ ∃ n, ⋃₀ V n = Set.univ)

theorem hasUnionFinSelection_def (ℱ 𝒢 : Set (Set (Set X))) : HasUnionFinSelection ℱ 𝒢 =
    (∀ U : ℕ → Set (Set X), (∀ n, U n ∈ ℱ) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite)
      ∧ (Set.range (fun n ↦ ⋃₀ V n) ∈ 𝒢 ∨ ∃ n, ⋃₀ V n = Set.univ)) := by rfl

@[simp, grind =] theorem hasUnionFinSelection_iff : HasUnionFinSelection ℱ 𝒢 ↔
    ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ ℱ) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite)
      ∧ (Set.range (fun n ↦ ⋃₀ V n) ∈ 𝒢 ∨ ∃ n, ⋃₀ V n = Set.univ) := by rfl

theorem HasUnionFinSelection.mono (h : HasUnionFinSelection ℱ 𝒢) (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') :
    HasUnionFinSelection ℱ' 𝒢' := fun U hU ↦
  let ⟨V, hV, hres⟩ := h U fun n ↦ hℱ (hU n); ⟨V, hV, hres.imp_left fun hm ↦ h𝒢 hm⟩

/-- $S_1(\mathcal{F}, \mathcal{G})$ implies $U_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
theorem HasSingleSelection.hasUnionFinSelection (h : HasSingleSelection ℱ 𝒢) :
    HasUnionFinSelection ℱ 𝒢 := fun U hU ↦ let ⟨u, hu, hr⟩ := h U hU
  ⟨fun n ↦ {u n}, fun n ↦ ⟨Set.singleton_subset_iff.mpr (hu n), Set.finite_singleton _⟩,
    Or.inl (by simpa only [Set.sUnion_singleton] using hr)⟩

/-- Selection principle $U_{\mathrm{fin}}^*(\mathcal{H}, \mathcal{K})$ for real functions. -/
def HasMinFinSelection (ℋ 𝒦 : Set (Set (X → ℝ))) : Prop :=
  ∀ F : ℕ → Set (X → ℝ), (∀ n, F n ∈ ℋ) → ∃ H : ℕ → Set (X → ℝ),
    (∀ n, H n ⊆ F n ∧ (H n).Finite) ∧ Set.range (fun n ↦ finMinFun (H n)) ∈ 𝒦

theorem hasMinFinSelection_def (ℋ 𝒦 : Set (Set (X → ℝ))) : HasMinFinSelection ℋ 𝒦 =
    (∀ F : ℕ → Set (X → ℝ), (∀ n, F n ∈ ℋ) → ∃ H : ℕ → Set (X → ℝ),
      (∀ n, H n ⊆ F n ∧ (H n).Finite) ∧ Set.range (fun n ↦ finMinFun (H n)) ∈ 𝒦) := by rfl

@[simp, grind =] theorem hasMinFinSelection_iff : HasMinFinSelection ℋ 𝒦 ↔
    ∀ F : ℕ → Set (X → ℝ), (∀ n, F n ∈ ℋ) → ∃ H : ℕ → Set (X → ℝ),
      (∀ n, H n ⊆ F n ∧ (H n).Finite) ∧ Set.range (fun n ↦ finMinFun (H n)) ∈ 𝒦 := by rfl

theorem HasMinFinSelection.mono (h : HasMinFinSelection ℋ 𝒦) (hℋ : ℋ' ⊆ ℋ) (h𝒦 : 𝒦 ⊆ 𝒦') :
    HasMinFinSelection ℋ' 𝒦' := fun F hF ↦
  let ⟨H, hH, hr⟩ := h F fun n ↦ hℋ (hF n); ⟨H, hH, h𝒦 hr⟩

/-- Guarded $U_{\mathrm{fin}}^*(\mathcal{H}, \mathcal{K})$ allowing a finite minimum to be `0`. -/
def HasMinFinOrZeroSelection (ℋ 𝒦 : Set (Set (X → ℝ))) : Prop :=
  ∀ F : ℕ → Set (X → ℝ), (∀ n, F n ∈ ℋ) → ∃ H : ℕ → Set (X → ℝ), (∀ n, H n ⊆ F n ∧ (H n).Finite)
    ∧ (Set.range (fun n ↦ finMinFun (H n)) ∈ 𝒦 ∨ ∃ n, finMinFun (H n) = 0)

theorem hasMinFinOrZeroSelection_def (ℋ 𝒦 : Set (Set (X → ℝ))) : HasMinFinOrZeroSelection ℋ 𝒦 =
    (∀ F : ℕ → Set (X → ℝ), (∀ n, F n ∈ ℋ) → ∃ H : ℕ → Set (X → ℝ), (∀ n, H n ⊆ F n ∧ (H n).Finite)
      ∧ (Set.range (fun n ↦ finMinFun (H n)) ∈ 𝒦 ∨ ∃ n, finMinFun (H n) = 0)) := by rfl

@[simp, grind =] theorem hasMinFinOrZeroSelection_iff : HasMinFinOrZeroSelection ℋ 𝒦 ↔
    ∀ F : ℕ → Set (X → ℝ), (∀ n, F n ∈ ℋ) → ∃ H : ℕ → Set (X → ℝ), (∀ n, H n ⊆ F n ∧ (H n).Finite)
      ∧ (Set.range (fun n ↦ finMinFun (H n)) ∈ 𝒦 ∨ ∃ n, finMinFun (H n) = 0) := by rfl

theorem HasMinFinOrZeroSelection.mono (h : HasMinFinOrZeroSelection ℋ 𝒦)
    (hℋ : ℋ' ⊆ ℋ) (h𝒦 : 𝒦 ⊆ 𝒦') : HasMinFinOrZeroSelection ℋ' 𝒦' := fun F hF ↦
  let ⟨H, hH, hres⟩ := h F fun n ↦ hℋ (hF n); ⟨H, hH, hres.imp_left fun hm ↦ h𝒦 hm⟩

/-- Guarded absolute-value $U_{\mathrm{fin}}^*$ allowing uniform convergence of $|H_n|$ minima. -/
def HasAbsMinFinOrUnifSelection (ℋ 𝒦 : Set (Set (X → ℝ))) : Prop :=
  ∀ F : ℕ → Set (X → ℝ), (∀ n, F n ∈ ℋ) → ∃ H : ℕ → Set (X → ℝ), (∀ n, H n ⊆ F n ∧ (H n).Finite) ∧
    (Set.range (fun n ↦ finMinFun ((fun f x ↦ |f x|) '' H n)) ∈ 𝒦 ∨
      ∀ ε > 0, ∃ n, ∀ x, finMinFun ((fun f x ↦ |f x|) '' H n) x < ε)

theorem hasAbsMinFinOrUnifSelection_def (ℋ 𝒦 : Set (Set (X → ℝ))) :
    HasAbsMinFinOrUnifSelection ℋ 𝒦 = (∀ F : ℕ → Set (X → ℝ), (∀ n, F n ∈ ℋ) →
      ∃ H : ℕ → Set (X → ℝ), (∀ n, H n ⊆ F n ∧ (H n).Finite) ∧
        (Set.range (fun n ↦ finMinFun ((fun f x ↦ |f x|) '' H n)) ∈ 𝒦 ∨
          ∀ ε > 0, ∃ n, ∀ x, finMinFun ((fun f x ↦ |f x|) '' H n) x < ε)) := by rfl

@[simp, grind =] theorem hasAbsMinFinOrUnifSelection_iff : HasAbsMinFinOrUnifSelection ℋ 𝒦 ↔
    ∀ F : ℕ → Set (X → ℝ), (∀ n, F n ∈ ℋ) → ∃ H : ℕ → Set (X → ℝ), (∀ n, H n ⊆ F n ∧ (H n).Finite)
      ∧ (Set.range (fun n ↦ finMinFun ((fun f x ↦ |f x|) '' H n)) ∈ 𝒦 ∨
          ∀ ε > 0, ∃ n, ∀ x, finMinFun ((fun f x ↦ |f x|) '' H n) x < ε) := by rfl

theorem HasAbsMinFinOrUnifSelection.mono (h : HasAbsMinFinOrUnifSelection ℋ 𝒦)
    (hℋ : ℋ' ⊆ ℋ) (h𝒦 : 𝒦 ⊆ 𝒦') : HasAbsMinFinOrUnifSelection ℋ' 𝒦' := fun F hF ↦
  let ⟨H, hH, hres⟩ := h F fun n ↦ hℋ (hF n); ⟨H, hH, hres.imp_left fun hm ↦ h𝒦 hm⟩

/-- Sequence selection principle $U_{\mathrm{fin}}^*$ on countable subfamilies. -/
def HasSeqMinFinSelection (ℋ 𝒦 : Set (Set (X → ℝ))) : Prop :=
  HasMinFinSelection (countableSubfamilies ℋ) (countableSubfamilies 𝒦)

theorem hasSeqMinFinSelection_def (ℋ 𝒦 : Set (Set (X → ℝ))) : HasSeqMinFinSelection ℋ 𝒦 =
    HasMinFinSelection (countableSubfamilies ℋ) (countableSubfamilies 𝒦) := by rfl

theorem hasSeqMinFinSelection_iff :
    HasSeqMinFinSelection ℋ 𝒦 ↔ HasMinFinSelection (countableSubfamilies ℋ) 𝒦 :=
  ⟨fun h ↦ h.mono Set.Subset.rfl (countableSubfamilies_subset 𝒦), fun h F hF ↦
    let ⟨H, hH, hr⟩ := h F hF
    ⟨H, hH, mem_countableSubfamilies_iff.mpr ⟨hr, Set.countable_range _⟩⟩⟩

theorem HasSeqMinFinSelection.mono (h : HasSeqMinFinSelection ℋ 𝒦) (hℋ : ℋ' ⊆ ℋ) (h𝒦 : 𝒦 ⊆ 𝒦') :
    HasSeqMinFinSelection ℋ' 𝒦' :=
  HasMinFinSelection.mono h (countableSubfamilies_mono hℋ) (countableSubfamilies_mono h𝒦)

/-- Sequence guarded absolute-value selection principle on countable subfamilies. -/
def HasSeqAbsMinFinOrUnifSelection (ℋ 𝒦 : Set (Set (X → ℝ))) : Prop :=
  HasAbsMinFinOrUnifSelection (countableSubfamilies ℋ) (countableSubfamilies 𝒦)

theorem hasSeqAbsMinFinOrUnifSelection_def (ℋ 𝒦 : Set (Set (X → ℝ))) :
    HasSeqAbsMinFinOrUnifSelection ℋ 𝒦 =
      HasAbsMinFinOrUnifSelection (countableSubfamilies ℋ) (countableSubfamilies 𝒦) := by rfl

theorem hasSeqAbsMinFinOrUnifSelection_iff : HasSeqAbsMinFinOrUnifSelection ℋ 𝒦 ↔
    HasAbsMinFinOrUnifSelection (countableSubfamilies ℋ) 𝒦 :=
  ⟨fun h ↦ h.mono Set.Subset.rfl (countableSubfamilies_subset 𝒦), fun h F hF ↦
    let ⟨H, hH, hres⟩ := h F hF
    ⟨H, hH, hres.imp_left fun hm ↦ mem_countableSubfamilies_iff.mpr ⟨hm, Set.countable_range _⟩⟩⟩

theorem HasSeqAbsMinFinOrUnifSelection.mono (h : HasSeqAbsMinFinOrUnifSelection ℋ 𝒦)
    (hℋ : ℋ' ⊆ ℋ) (h𝒦 : 𝒦 ⊆ 𝒦') : HasSeqAbsMinFinOrUnifSelection ℋ' 𝒦' :=
  HasAbsMinFinOrUnifSelection.mono h (countableSubfamilies_mono hℋ) (countableSubfamilies_mono h𝒦)

/-- $S_1(\mathcal{H}, \mathcal{K})$ implies $U_{\mathrm{fin}}^*(\mathcal{H}, \mathcal{K})$. -/
theorem HasSingleSelection.hasMinFinSelection (h : HasSingleSelection ℋ 𝒦) :
    HasMinFinSelection ℋ 𝒦 := fun F hF ↦ let ⟨u, hu, hr⟩ := h F hF
  ⟨fun n ↦ {u n}, fun n ↦ ⟨Set.singleton_subset_iff.mpr (hu n), Set.finite_singleton _⟩,
    by simpa only [finMinFun_singleton_eq] using hr⟩

/-- $U_{\mathrm{fin}}^*(\mathcal{H}, \mathcal{K})$ implies `HasMinFinOrZeroSelection ℋ 𝒦`. -/
theorem HasMinFinSelection.hasMinFinOrZeroSelection (h : HasMinFinSelection ℋ 𝒦) :
    HasMinFinOrZeroSelection ℋ 𝒦 := fun F hF ↦ let ⟨H, hH, hr⟩ := h F hF; ⟨H, hH, Or.inl hr⟩

/-- On nonnegative families, $U_{\mathrm{fin}}^*$ implies `HasAbsMinFinOrUnifSelection`. -/
theorem HasMinFinSelection.hasAbsMinFinOrUnifSelection_of_nonneg (h : HasMinFinSelection ℋ 𝒦)
    (hnn : ∀ F ∈ ℋ, ∀ f ∈ F, ∀ x, 0 ≤ f x) : HasAbsMinFinOrUnifSelection ℋ 𝒦 := fun F hF ↦
  let ⟨H, hH, hr⟩ := h F hF
  ⟨H, hH, Or.inl (by
    have himg : ∀ n, (fun f x ↦ |f x|) '' H n = H n := fun n ↦ Set.ext fun g ↦
      ⟨fun ⟨f, hf, hfg⟩ ↦ (hfg ▸ funext fun x ↦
          (abs_of_nonneg (hnn _ (hF n) f ((hH n).1 hf) x)).symm : f = g) ▸ hf,
        fun hg ↦ ⟨g, hg, funext fun x ↦ abs_of_nonneg (hnn _ (hF n) g ((hH n).1 hg) x)⟩⟩
    simpa only [himg] using hr)⟩

/-- $U_{\mathrm{fin}}^*(\mathcal{H}, \mathcal{K})$ implies its sequence variant. -/
theorem HasMinFinSelection.hasSeqMinFinSelection (h : HasMinFinSelection ℋ 𝒦) :
    HasSeqMinFinSelection ℋ 𝒦 :=
  hasSeqMinFinSelection_iff.mpr (h.mono (countableSubfamilies_subset ℋ) Set.Subset.rfl)

/-- `HasAbsMinFinOrUnifSelection ℋ 𝒦` implies its sequence variant. -/
theorem HasAbsMinFinOrUnifSelection.hasSeqAbsMinFinOrUnifSelection
    (h : HasAbsMinFinOrUnifSelection ℋ 𝒦) : HasSeqAbsMinFinOrUnifSelection ℋ 𝒦 :=
  hasSeqAbsMinFinOrUnifSelection_iff.mpr (h.mono (countableSubfamilies_subset ℋ) Set.Subset.rfl)
end CoverAndFunctionFamilies
end SelectionPrinciples

/-! ### Proper versus large cover targets -/
section ProperVsLarge
variable {X : Type*} {𝒜 : Set (Set X)}

private lemma exists_finset_not_subset_of_finite_proper {ℬ : Set (Set X)} (hℬ : ℬ.Finite)
    (huniv : Set.univ ∉ ℬ) : ∃ F : Finset X, ∀ W ∈ ℬ, ¬ ((F : Set X) ⊆ W) := by
  classical
  choose f hf using fun W : ℬ ↦ show ∃ y : X, y ∉ W.val by
    by_contra hall; push Not at hall; exact huniv (Set.eq_univ_iff_forall.mpr hall ▸ W.property)
  exact ⟨hℬ.toFinset.attach.image fun W ↦ f ⟨W.val, hℬ.mem_toFinset.mp W.property⟩, fun W hW hsub ↦
    hf ⟨W, hW⟩ (hsub (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨W, hℬ.mem_toFinset.mpr hW⟩, Finset.mem_attach _ _, rfl⟩)))⟩

private lemma range_unpair_eq {α : Type*} (f : ℕ → ℕ → α) :
    Set.range (fun k ↦ f (Nat.unpair k).1 (Nat.unpair k).2) = ⋃ n, Set.range (f n) := by
  ext _; simp only [Set.mem_range, Set.mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, _, hk⟩, fun ⟨n, m, h⟩ ↦ ⟨Nat.pair n m, by simpa using h⟩⟩

private lemma iUnion_unpair_eq {α : Type*} (f : ℕ → ℕ → Set α) :
    (⋃ k, f (Nat.unpair k).1 (Nat.unpair k).2) = ⋃ n, ⋃ m, f n m := by
  ext _; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, _, hk⟩, fun ⟨n, m, h⟩ ↦ ⟨Nat.pair n m, by simpa using h⟩⟩

private lemma largeCover_of_row_filter {Row : Type*} (rowSlice : Row → ℕ → Set (Set X))
    (P : ℕ → Row → Prop) (hfin : ∀ r k, (rowSlice r k).Finite)
    (hcov : ∀ r, (⋃ k, rowSlice r k) ∈ properCoversIn 𝒜)
    (hnext : ∀ (n : ℕ) (F : Finset X), ∃ r : Row, P n r ∧
      ∀ k, ∀ W ∈ rowSlice r k, ∀ x ∈ W, (F : Set X) ⊆ W) :
    ∃ row : ℕ → Row, (∀ n, P n (row n)) ∧ (⋃ n, ⋃ k, rowSlice (row n) k) ∈ largeCoversIn 𝒜 := by
  classical
  choose step hstepP hstepAvoid using fun (n : ℕ) (prev : ∀ i, i < n → Row) ↦ show ∃ r : Row,
      P n r ∧ ∀ k W x, W ∈ rowSlice r k → x ∈ W →
          ∀ i j : Fin n, W ∉ rowSlice (prev i.val i.isLt) j by
    obtain ⟨F, hF⟩ := exists_finset_not_subset_of_finite_proper
      (Set.finite_iUnion fun p : Fin n × Fin n ↦ hfin (prev p.1.val p.1.isLt) p.2) fun hB ↦
        let ⟨⟨i, j⟩, hij⟩ := Set.mem_iUnion.mp hB
        (isProperCover_iff.mp (mem_properCoversIn_iff.mp (hcov (prev i.val i.isLt))).2).2
          (Set.mem_iUnion.mpr ⟨j, hij⟩)
    obtain ⟨r, hPr, hrF⟩ := hnext n F
    exact ⟨r, hPr, fun k W x hW hx i j hij ↦
      hF W (Set.mem_iUnion.mpr ⟨(i, j), hij⟩) (hrF k W hW x hx)⟩
  let row : ℕ → Row := WellFounded.fix Nat.lt_wfRel.wf step
  have hrow : ∀ n, row n = step n (fun i _ ↦ row i) := WellFounded.fix_eq Nat.lt_wfRel.wf step
  refine ⟨row, fun n ↦ hrow n ▸ hstepP n _, mem_largeCoversIn_iff.mpr
    ⟨Set.iUnion_subset fun n ↦ (mem_properCoversIn_iff.mp (hcov (row n))).1,
      isLargeCover_iff.mpr ⟨isProperCover_iff.mpr ⟨Set.eq_univ_iff_forall.mpr fun x ↦
        let ⟨W, hW, hxW⟩ := (mem_properCoversIn_iff.mp (hcov (row 0))).2.exists_mem x
        Set.mem_sUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨0, hW⟩, hxW⟩, fun hu ↦
          let ⟨n, hn⟩ := Set.mem_iUnion.mp hu
          (isProperCover_iff.mp (mem_properCoversIn_iff.mp (hcov (row n))).2).2 hn⟩,
        fun x ↦ by_contra fun hfinS ↦ ?_⟩⟩⟩
  rw [Set.not_infinite] at hfinS; let S := {W ∈ ⋃ n, ⋃ k, rowSlice (row n) k | x ∈ W}
  choose fi fj hfj using fun W : S ↦ show ∃ i j, W.val ∈ rowSlice (row i) j from
    let ⟨i, hi⟩ := Set.mem_iUnion.mp W.property.1; let ⟨j, hj⟩ := Set.mem_iUnion.mp hi; ⟨i, j, hj⟩
  let M : Finset ℕ := hfinS.toFinset.attach.image fun W ↦
    max (fi ⟨W.val, hfinS.mem_toFinset.mp W.property⟩)
        (fj ⟨W.val, hfinS.mem_toFinset.mp W.property⟩) + 1
  obtain ⟨W, hW, hxW⟩ := (mem_properCoversIn_iff.mp (hcov (row (M.sup id)))).2.exists_mem x
  let ⟨k, hk⟩ := Set.mem_iUnion.mp (hrow _ ▸ hW)
  have hWS : W ∈ S := ⟨Set.mem_iUnion.mpr ⟨M.sup id, hW⟩, hxW⟩
  have hle : max (fi ⟨W, hWS⟩) (fj ⟨W, hWS⟩) + 1 ≤ M.sup id := Finset.le_sup (f := id)
    (Finset.mem_image.mpr ⟨⟨W, hfinS.mem_toFinset.mpr hWS⟩, Finset.mem_attach _ _, rfl⟩)
  exact hstepAvoid (M.sup id) (fun i _ ↦ row i) k W x hk hxW
    ⟨fi ⟨W, hWS⟩, lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_le hle)⟩
    ⟨fj ⟨W, hWS⟩, lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hle)⟩ (hfj ⟨W, hWS⟩)

private lemma countable_omegaCoversIn_filter_finset {𝒰 : Set (Set X)}
    (h𝒰 : 𝒰 ∈ countableSubfamilies (omegaCoversIn 𝒜)) (F : Finset X) :
    {U ∈ 𝒰 | (F : Set X) ⊆ U} ∈ countableSubfamilies (omegaCoversIn 𝒜) := by
  classical
  have hcnt := mem_countableSubfamilies_iff.mp h𝒰; have h𝒰' := mem_omegaCoversIn_iff.mp hcnt.1
  have hOm := isOmegaCover_iff.mp h𝒰'.2
  exact mem_countableSubfamilies_iff.mpr ⟨mem_omegaCoversIn_iff.mpr ⟨fun _ hU ↦ h𝒰'.1 hU.1,
    isOmegaCover_iff_isUnrestrictedOmegaCover.mpr ⟨isUnrestrictedOmegaCover_iff.mpr fun A ↦
      let ⟨U, hU, hAF⟩ := hOm.2 (A ∪ F)
      ⟨U, ⟨hU, fun _ hx ↦ hAF (by simp [hx])⟩, fun _ hx ↦ hAF (by simp [hx])⟩,
      fun hu ↦ (isProperCover_iff.mp hOm.1).2 hu.1⟩⟩, hcnt.2.mono (Set.sep_subset 𝒰 _)⟩

private lemma gammaCoversIn_filter_finset {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ∈ gammaCoversIn 𝒜)
    (F : Finset X) : {U ∈ 𝒰 | (F : Set X) ⊆ U} ∈ gammaCoversIn 𝒜 := by
  have h𝒰' := mem_gammaCoversIn_iff.mp h𝒰
  rw [show {U ∈ 𝒰 | (F : Set X) ⊆ U} = 𝒰 \ ⋃ x ∈ (F : Set X), {U ∈ 𝒰 | x ∉ U} by
    ext U; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, not_exists]
    exact ⟨fun ⟨hU, hFU⟩ ↦ ⟨hU, fun _ hx hb ↦ hb.2 (hFU hx)⟩,
      fun ⟨hU, hno⟩ ↦ ⟨hU, fun x hx ↦ by_contra fun hxn ↦ hno x hx ⟨hU, hxn⟩⟩⟩]
  exact mem_gammaCoversIn_iff.mpr ⟨Set.sdiff_subset.trans h𝒰'.1,
    h𝒰'.2.diff_finite (F.finite_toSet.biUnion fun x _ ↦ (isGammaCover_iff.mp h𝒰'.2).2.2 x)⟩

private lemma hasUnionFinSelection_of_exists_finite_cover {U : ℕ → Set (Set X)}
    {𝒢 : Set (Set (Set X))} (hex : ∃ k, ∃ F ⊆ U k, F.Finite ∧ ⋃₀ F = Set.univ) :
    ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
      (Set.range (fun n ↦ ⋃₀ V n) ∈ 𝒢 ∨ ∃ n, ⋃₀ V n = Set.univ) := by
  classical
  rcases hex with ⟨k₀, F₀, hF₀sub, hF₀fin, hF₀cov⟩
  exact ⟨fun k ↦ if k = k₀ then F₀ else ∅, fun k ↦ by
    dsimp only; split_ifs with hk
    · subst hk; exact ⟨hF₀sub, hF₀fin⟩
    · exact ⟨Set.empty_subset _, Set.finite_empty⟩, Or.inr ⟨k₀, by simp [hF₀cov]⟩⟩

/-- If $\Phi$ is closed under finite-set filtering, then
$S_1(\Phi, \mathcal{O}(\mathcal{A})) \iff S_1(\Phi, \Lambda(\mathcal{A}))$. -/
theorem hasSingleSelection_properCoversIn_iff_largeCoversIn {Φ : Set (Set (Set X))}
    (hΦ : ∀ 𝒰 ∈ Φ, ∀ F : Finset X, {U ∈ 𝒰 | (F : Set X) ⊆ U} ∈ Φ) :
    HasSingleSelection Φ (properCoversIn 𝒜) ↔ HasSingleSelection Φ (largeCoversIn 𝒜) := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ h.mono Set.Subset.rfl (largeCoversIn_subset_properCoversIn 𝒜)⟩
  obtain ⟨row, hrowP, hlarge⟩ := largeCover_of_row_filter (𝒜 := 𝒜)
    (Row := {u : ℕ → Set X // Set.range u ∈ properCoversIn 𝒜})
    (fun r k ↦ {r.val k}) (fun n r ↦ ∀ m, r.val m ∈ U (Nat.pair n m))
        (fun _ _ ↦ Set.finite_singleton _)
    (fun r ↦ by simpa [Set.iUnion_singleton_eq_range] using r.property) fun n F ↦ by
      obtain ⟨u, hu, hrng⟩ := h (fun m ↦ {W ∈ U (Nat.pair n m) | (F : Set X) ⊆ W})
        fun m ↦ hΦ _ (hU _) F
      exact ⟨⟨u, hrng⟩, fun m ↦ (hu m).1, fun m _ hW _ _ ↦ hW ▸ (hu m).2⟩
  exact ⟨fun k ↦ (row (Nat.unpair k).1).val (Nat.unpair k).2,
    fun k ↦ by simpa [Nat.pair_unpair] using hrowP (Nat.unpair k).1 (Nat.unpair k).2,
    (range_unpair_eq fun n m ↦ (row n).val m) ▸ by
      simpa only [Set.iUnion_singleton_eq_range] using hlarge⟩

/-- If $\Phi$ is closed under finite-set filtering, then
$S_{\mathrm{fin}}(\Phi, \mathcal{O}(\mathcal{A})) \iff
S_{\mathrm{fin}}(\Phi, \Lambda(\mathcal{A}))$. -/
theorem hasFinSelection_properCoversIn_iff_largeCoversIn {Φ : Set (Set (Set X))}
    (hΦ : ∀ 𝒰 ∈ Φ, ∀ F : Finset X, {U ∈ 𝒰 | (F : Set X) ⊆ U} ∈ Φ) :
    HasFinSelection Φ (properCoversIn 𝒜) ↔ HasFinSelection Φ (largeCoversIn 𝒜) := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ h.mono Set.Subset.rfl (largeCoversIn_subset_properCoversIn 𝒜)⟩
  obtain ⟨row, hrowP, hlarge⟩ := largeCover_of_row_filter (𝒜 := 𝒜)
    (Row := {V : ℕ → Set (Set X) // (∀ m, (V m).Finite) ∧ (⋃ m, V m) ∈ properCoversIn 𝒜})
    (fun r k ↦ r.val k) (fun n r ↦ ∀ m, r.val m ⊆ U (Nat.pair n m)) (fun r k ↦ r.property.1 k)
        (fun r ↦ r.property.2)
    fun n F ↦ by
      obtain ⟨V, hV, hun⟩ := h (fun m ↦ {W ∈ U (Nat.pair n m) | (F : Set X) ⊆ W})
        fun m ↦ hΦ _ (hU _) F
      exact ⟨⟨V, fun m ↦ (hV m).2, hun⟩, fun m _ hW ↦ ((hV m).1 hW).1,
        fun m _ hW _ _ ↦ ((hV m).1 hW).2⟩
  exact ⟨fun k ↦ (row (Nat.unpair k).1).val (Nat.unpair k).2,
    fun k ↦ ⟨by simpa [Nat.pair_unpair] using hrowP (Nat.unpair k).1 (Nat.unpair k).2,
      (row (Nat.unpair k).1).property.1 _⟩, (iUnion_unpair_eq fun n m ↦ (row n).val m) ▸ hlarge⟩

/-- If $\Phi$ is closed under finite-set filtering, then
$U_{\mathrm{fin}}(\Phi, \mathcal{O}(\mathcal{A})) \iff
U_{\mathrm{fin}}(\Phi, \Lambda(\mathcal{A}))$. -/
theorem hasUnionFinSelection_properCoversIn_iff_largeCoversIn {Φ : Set (Set (Set X))}
    (hΦ : ∀ 𝒰 ∈ Φ, ∀ F : Finset X, {U ∈ 𝒰 | (F : Set X) ⊆ U} ∈ Φ) :
    HasUnionFinSelection Φ (properCoversIn 𝒜) ↔ HasUnionFinSelection Φ (largeCoversIn 𝒜) := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ h.mono Set.Subset.rfl (largeCoversIn_subset_properCoversIn 𝒜)⟩
  by_cases hex : ∃ k, ∃ F ⊆ U k, F.Finite ∧ ⋃₀ F = Set.univ
  · exact hasUnionFinSelection_of_exists_finite_cover hex
  push Not at hex
  obtain ⟨row, hrowP, hlarge⟩ := largeCover_of_row_filter (𝒜 := 𝒜)
    (Row := {V : ℕ → Set (Set X) // (∀ m, (V m).Finite) ∧
      Set.range (fun m ↦ ⋃₀ V m) ∈ properCoversIn 𝒜})
    (fun r k ↦ {⋃₀ r.val k}) (fun n r ↦ ∀ m, r.val m ⊆ U (Nat.pair n m))
    (fun _ _ ↦ Set.finite_singleton _)
    (fun r ↦ by simpa [Set.iUnion_singleton_eq_range] using r.property.2) fun n F ↦ by
      obtain ⟨V, hV, hres⟩ := h (fun m ↦ {W ∈ U (Nat.pair n m) | (F : Set X) ⊆ W})
        fun m ↦ hΦ _ (hU _) F
      exact ⟨⟨V, fun m ↦ (hV m).2, hres.elim id fun ⟨m, hm⟩ ↦
          (hex _ (V m) (fun W hW ↦ ((hV m).1 hW).1) (hV m).2 hm).elim⟩,
        fun m _ hW ↦ ((hV m).1 hW).1, fun m _ hW _ hx ↦
          let ⟨Z, hZ, _⟩ := Set.mem_sUnion.mp (hW ▸ hx)
          hW ▸ (((hV m).1 hZ).2.trans (Set.subset_sUnion_of_mem hZ))⟩
  exact ⟨fun k ↦ (row (Nat.unpair k).1).val (Nat.unpair k).2,
    fun k ↦ ⟨by simpa [Nat.pair_unpair] using hrowP (Nat.unpair k).1 (Nat.unpair k).2,
      (row (Nat.unpair k).1).property.1 _⟩, Or.inl ((range_unpair_eq fun n m ↦ ⋃₀
          (row n).val m) ▸ by
        simpa only [Set.iUnion_singleton_eq_range] using hlarge)⟩

/-- $S_1(\Omega_{\mathrm{cnt}}, \mathcal{O}) \iff S_1(\Omega_{\mathrm{cnt}}, \Lambda)$. -/
theorem hasSingleSelection_countable_omega_proper_iff_large :
    HasSingleSelection (countableSubfamilies (omegaCoversIn 𝒜)) (properCoversIn 𝒜) ↔
      HasSingleSelection (countableSubfamilies (omegaCoversIn 𝒜)) (largeCoversIn 𝒜) :=
  hasSingleSelection_properCoversIn_iff_largeCoversIn fun _ ↦ countable_omegaCoversIn_filter_finset

/-- $S_1(\Gamma, \mathcal{O}) \iff S_1(\Gamma, \Lambda)$. -/
theorem hasSingleSelection_gamma_proper_iff_large :
    HasSingleSelection (gammaCoversIn 𝒜) (properCoversIn 𝒜) ↔
      HasSingleSelection (gammaCoversIn 𝒜) (largeCoversIn 𝒜) :=
  hasSingleSelection_properCoversIn_iff_largeCoversIn fun _ ↦ gammaCoversIn_filter_finset

/-- $S_{\mathrm{fin}}(\Omega_{\mathrm{cnt}}, \mathcal{O}) \iff
S_{\mathrm{fin}}(\Omega_{\mathrm{cnt}}, \Lambda)$. -/
theorem hasFinSelection_countable_omega_proper_iff_large :
    HasFinSelection (countableSubfamilies (omegaCoversIn 𝒜)) (properCoversIn 𝒜) ↔
      HasFinSelection (countableSubfamilies (omegaCoversIn 𝒜)) (largeCoversIn 𝒜) :=
  hasFinSelection_properCoversIn_iff_largeCoversIn fun _ ↦ countable_omegaCoversIn_filter_finset

/-- $S_{\mathrm{fin}}(\Gamma, \mathcal{O}) \iff S_{\mathrm{fin}}(\Gamma, \Lambda)$. -/
theorem hasFinSelection_gamma_proper_iff_large :
    HasFinSelection (gammaCoversIn 𝒜) (properCoversIn 𝒜) ↔
      HasFinSelection (gammaCoversIn 𝒜) (largeCoversIn 𝒜) :=
  hasFinSelection_properCoversIn_iff_largeCoversIn fun _ ↦ gammaCoversIn_filter_finset

/-- $U_{\mathrm{fin}}(\Omega_{\mathrm{cnt}}, \mathcal{O}) \iff
U_{\mathrm{fin}}(\Omega_{\mathrm{cnt}}, \Lambda)$. -/
theorem hasUnionFinSelection_countable_omega_proper_iff_large :
    HasUnionFinSelection (countableSubfamilies (omegaCoversIn 𝒜)) (properCoversIn 𝒜) ↔
      HasUnionFinSelection (countableSubfamilies (omegaCoversIn 𝒜)) (largeCoversIn 𝒜) :=
  hasUnionFinSelection_properCoversIn_iff_largeCoversIn fun _ ↦
    countable_omegaCoversIn_filter_finset

/-- $U_{\mathrm{fin}}(\Gamma, \mathcal{O}) \iff U_{\mathrm{fin}}(\Gamma, \Lambda)$. -/
theorem hasUnionFinSelection_gamma_proper_iff_large :
    HasUnionFinSelection (gammaCoversIn 𝒜) (properCoversIn 𝒜) ↔
      HasUnionFinSelection (gammaCoversIn 𝒜) (largeCoversIn 𝒜) :=
  hasUnionFinSelection_properCoversIn_iff_largeCoversIn fun _ ↦ gammaCoversIn_filter_finset
end ProperVsLarge

/-! ### Sequential characterizations of $\Gamma(\mathcal{A})$ targets -/
section GammaSequential
variable {X : Type*} {𝒜 : Set (Set X)}

private abbrev HasRefSeq (Φ : Set (Set (Set X))) : Prop := ∀ U : ℕ → Set (Set X),
  (∀ n, U n ∈ Φ) → ∃ W : ℕ → Set (Set X), (∀ n, W n ∈ Φ) ∧ ∀ ⦃m n⦄, m ≤ n → IsRefinement (W n) (U m)

private abbrev SeqSingleEvt (Φ : Set (Set (Set X))) : Prop := ∀ U : ℕ → Set (Set X),
  (∀ n, U n ∈ Φ) → ∃ u : ℕ → Set X, (∀ n, u n ∈ U n) ∧ ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ u n

private abbrev SeqFinAllEvt (Φ : Set (Set (Set X))) : Prop := ∀ U : ℕ → Set (Set X),
  (∀ n, U n ∈ Φ) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite ∧ (V n).Nonempty) ∧
    ∀ x : X, ∀ᶠ n in Filter.atTop, ∀ W ∈ V n, x ∈ W

private abbrev SeqFinInfEvt (Φ : Set (Set (Set X))) : Prop := ∀ U : ℕ → Set (Set X),
  (∀ n, U n ∈ Φ) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
    {n : ℕ | (V n).Nonempty}.Infinite ∧ ∀ x : X, ∀ᶠ n in Filter.atTop, ∀ W ∈ V n, x ∈ W

private abbrev SeqUnionEvt (Φ : Set (Set (Set X))) : Prop := ∀ U : ℕ → Set (Set X),
  (∀ n, U n ∈ Φ) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
    ((∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ V n) ∨ ∃ n, ⋃₀ V n = Set.univ)

private lemma exists_strictMono_injective_of_infinite_iUnion {α : Type*} {Y : ℕ → Set α}
    (hfin : ∀ n, (Y n).Finite) (hinf : (⋃ n, Y n).Infinite) :
    ∃ (φ : ℕ → ℕ) (y : ℕ → α), StrictMono φ ∧ Function.Injective y ∧ ∀ k, y k ∈ Y (φ k) := by
  choose nextM hgt nextA hmem hnot using fun k : ℕ ↦ show ∃ m > k, ∃ a ∈ Y m, a ∉ ⋃ i ≤ k, Y i by
    obtain ⟨a, haU, hno⟩ := (hinf.sdiff ((Set.finite_Iic k).biUnion fun i _ ↦ hfin i)).nonempty
    let ⟨m, hm⟩ := Set.mem_iUnion.mp haU
    exact ⟨m, Nat.lt_of_not_ge fun hle ↦ hno (Set.mem_iUnion₂.mpr ⟨m, hle, hm⟩), a, hm, hno⟩
  let ⟨a₀, ha₀U⟩ := hinf.nonempty; let ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp ha₀U
  let st : ℕ → ℕ × α := Nat.rec (m₀, a₀) fun _ p ↦ (nextM p.1, nextA p.1)
  have hmono : StrictMono (fun k ↦ (st k).1) := strictMono_nat_of_lt_succ fun k ↦ hgt (st k).1
  have hst : ∀ k, (st k).2 ∈ Y (st k).1 | 0 => hm₀ | k + 1 => hmem (st k).1
  refine ⟨fun k ↦ (st k).1, fun k ↦ (st k).2, hmono, fun a b hab ↦ ?_, hst⟩
  wlog hlt : a < b generalizing a b
  · exact (lt_or_eq_of_le (Nat.le_of_not_lt hlt)).elim (fun hba ↦ (this b a hab.symm hba).symm)
      Eq.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt)
  exact (hnot (st k).1 (Set.mem_iUnion₂.mpr ⟨(st a).1, hmono.monotone (Nat.lt_succ_iff.mp hlt), by
    dsimp only at hab; change (st (k + 1)).2 ∈ Y (st a).1; rw [← hab]; exact hst a⟩)).elim

private lemma eventually_mem_of_injective_sub_gamma {𝒰 : Set (Set X)} (h : IsGammaCover 𝒰)
    {u : ℕ → Set X} (hinj : Function.Injective u) (hsub : ∀ n, u n ∈ 𝒰) (x : X) :
    ∀ᶠ n in Filter.atTop, x ∈ u n := by
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  simpa [Set.compl_ofPred] using
    (((isGammaCover_iff.mp h).2.2 x).preimage hinj.injOn).subset fun n hn ↦ ⟨hsub n, hn⟩

private lemma sUnion_mem_of_union_closed (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∪ V ∈ 𝒜)
    {F : Set (Set X)} (hFsub : F ⊆ 𝒜) (hFfin : F.Finite) (hFne : F.Nonempty) : ⋃₀ F ∈ 𝒜 :=
  Set.Finite.induction_on (motive := fun s _ ↦ s ⊆ 𝒜 → s.Nonempty → ⋃₀ s ∈ 𝒜) F hFfin
    (fun _ h ↦ (Set.not_nonempty_empty h).elim) (fun {U s} _ _ ih hsub _ ↦ by
      rw [Set.sUnion_insert]
      by_cases hs : s.Nonempty
      · exact h𝒜 U (hsub (Set.mem_insert U s)) _ (ih ((Set.subset_insert U s).trans hsub) hs)
      · rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.sUnion_empty, Set.union_empty]
        exact hsub (Set.mem_insert U s)) hFsub hFne

private lemma padNonempty {U V : ℕ → Set (Set X)} (hV : ∀ n, V n ⊆ U n ∧ (V n).Finite)
    (hneU : ∀ n, (U n).Nonempty) :
    ∃ V' : ℕ → Set (Set X), (∀ n, V' n ⊆ U n ∧ (V' n).Finite ∧ (V' n).Nonempty) ∧
      (∀ n, ⋃₀ V n ⊆ ⋃₀ V' n) ∧ ∀ n, (V n).Nonempty → V' n = V n := by
  classical
  choose w hw using hneU
  exact ⟨fun n ↦ if (V n).Nonempty then V n else {w n}, fun n ↦ by
    dsimp only; split_ifs with hne
    · exact ⟨(hV n).1, (hV n).2, hne⟩
    · exact ⟨Set.singleton_subset_iff.mpr (hw n), Set.finite_singleton _, Set.singleton_nonempty _⟩,
    fun n ↦ by
      dsimp only; split_ifs with hne
      · exact Set.Subset.rfl
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.sUnion_empty]; exact Set.empty_subset _,
    fun n h ↦ by simp [h]⟩

private lemma hasFinSelection_gamma_implies_single_evt {Φ : Set (Set (Set X))} (href : HasRefSeq Φ)
    (h : HasFinSelection Φ (gammaCoversIn 𝒜)) : SeqSingleEvt Φ := fun U hU ↦ by
  obtain ⟨W, hWmem, hWref⟩ := href U hU; obtain ⟨Y, hY, hgam⟩ := h W hWmem
  have hG := (mem_gammaCoversIn_iff.mp hgam).2
  obtain ⟨φ, y, hφmono, hyinj, hymem⟩ :=
    exists_strictMono_injective_of_infinite_iUnion (fun n ↦ (hY n).2) (isGammaCover_iff.mp hG).2.1
  choose u hu hyu using fun n ↦
    (isRefinement_iff.mp (hWref (hφmono.id_le n))) (y n) ((hY (φ n)).1 (hymem n))
  exact ⟨u, hu, fun x ↦ (eventually_mem_of_injective_sub_gamma hG hyinj
    (fun n ↦ Set.mem_iUnion.mpr ⟨φ n, hymem n⟩) x).mono fun n hx ↦ hyu n hx⟩

private lemma hasSingleSelection_gamma_iff_of_ref {Φ : Set (Set (Set X))}
    (hΦsub : Φ ⊆ properCoversIn 𝒜) (href : HasRefSeq Φ) :
    HasSingleSelection Φ (gammaCoversIn 𝒜) ↔ SeqSingleEvt Φ :=
  ⟨fun h ↦ hasFinSelection_gamma_implies_single_evt href h.hasFinSelection, fun h U hU ↦
    let ⟨u, hu, hevt⟩ := h U hU
    ⟨u, hu, mem_gammaCoversIn_iff.mpr ⟨fun _ ⟨n, hn⟩ ↦
      hn ▸ (mem_properCoversIn_iff.mp (hΦsub (hU n))).1 (hu n),
      isGammaCover_range_of_eventually_mem (fun n hn ↦
        (isProperCover_iff.mp (mem_properCoversIn_iff.mp (hΦsub (hU n))).2).2 (hn ▸ hu n)) hevt⟩⟩⟩

private lemma hasFinSelection_gamma_iff_both {Φ : Set (Set (Set X))}
    (hΦsub : Φ ⊆ properCoversIn 𝒜) (href : HasRefSeq Φ) :
    (HasFinSelection Φ (gammaCoversIn 𝒜) ↔ SeqFinAllEvt Φ) ∧
      (HasFinSelection Φ (gammaCoversIn 𝒜) ↔ SeqFinInfEvt Φ) := by
  have h1 : HasFinSelection Φ (gammaCoversIn 𝒜) → SeqFinAllEvt Φ := fun h U hU ↦
    let ⟨u, hu, hevt⟩ := hasFinSelection_gamma_implies_single_evt href h U hU
    ⟨fun n ↦ {u n}, fun n ↦ ⟨Set.singleton_subset_iff.mpr (hu n), Set.finite_singleton _,
      Set.singleton_nonempty _⟩, fun x ↦ (hevt x).mono fun _ hx _ hW ↦ hW ▸ hx⟩
  have h2 : SeqFinInfEvt Φ → HasFinSelection Φ (gammaCoversIn 𝒜) := fun h U hU ↦ by
    obtain ⟨V, hV, hinf, hevt⟩ := h U hU
    have huniv : Set.univ ∉ ⋃ n, V n := fun hu ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hu
      (isProperCover_iff.mp (mem_properCoversIn_iff.mp (hΦsub (hU n))).2).2 ((hV n).1 hn)
    refine ⟨V, hV, mem_gammaCoversIn_iff.mpr
      ⟨Set.iUnion_subset fun n ↦ (hV n).1.trans (mem_properCoversIn_iff.mp (hΦsub (hU n))).1,
        isGammaCover_iff_isUnrestrictedGammaCover.mpr ⟨isUnrestrictedGammaCover_iff.mpr
          ⟨by_contra fun hfin ↦ ?_, fun x ↦ ?_⟩, huniv⟩⟩⟩
    · rw [Set.not_infinite] at hfin
      obtain ⟨F, hF⟩ := exists_finset_not_subset_of_finite_proper hfin huniv
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((Filter.eventually_all_finset F).mpr fun x _ ↦ hevt x)
      obtain ⟨n, ⟨W, hW⟩, hnN⟩ := (hinf.sdiff (Set.finite_Iio N)).nonempty
      exact hF W (Set.mem_iUnion.mpr ⟨n, hW⟩) fun x hx ↦ hN n (Nat.le_of_not_lt hnN) x hx W hW
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hevt x)
      exact ((Set.finite_Iio N).biUnion fun n _ ↦ (hV n).2).subset fun W ⟨hW, hxW⟩ ↦
        let ⟨n, hn⟩ := Set.mem_iUnion.mp hW
        Set.mem_biUnion (Nat.lt_of_not_ge fun hge ↦ hxW (hN n hge W hn)) hn
  have hall : SeqFinAllEvt Φ → SeqFinInfEvt Φ := fun h U hU ↦ let ⟨V, hV, hevt⟩ := h U hU
    ⟨V, fun n ↦ ⟨(hV n).1, (hV n).2.1⟩, Set.infinite_univ.mono fun n _ ↦ (hV n).2.2, hevt⟩
  exact ⟨⟨h1, fun h ↦ h2 (hall h)⟩, ⟨fun h ↦ hall (h1 h), h2⟩⟩

private lemma lift_refinement_sUnion {W U Y : Set (Set X)} (hRef : IsRefinement W U)
    (hYW : Y ⊆ W) (hYfin : Y.Finite) : ∃ V ⊆ U, V.Finite ∧ ⋃₀ Y ⊆ ⋃₀ V := by
  choose f hfU hfsub using fun Z : Y ↦ (isRefinement_iff.mp hRef) Z.val (hYW Z.property)
  exact ⟨Set.range f, fun _ ⟨Z, hZ⟩ ↦ hZ ▸ hfU Z,
    have : Finite Y := hYfin.to_subtype; Set.finite_range f, fun _ hx ↦
    let ⟨Z, hZ, hxZ⟩ := Set.mem_sUnion.mp hx
    Set.mem_sUnion.mpr ⟨f ⟨Z, hZ⟩, ⟨⟨Z, hZ⟩, rfl⟩, hfsub ⟨Z, hZ⟩ hxZ⟩⟩

private lemma hasUnionFinSelection_gamma_implies_of_ref {Φ : Set (Set (Set X))} (href : HasRefSeq Φ)
    (h : HasUnionFinSelection Φ (gammaCoversIn 𝒜)) : SeqUnionEvt Φ := fun U hU ↦ by
  classical
  obtain ⟨W, hWmem, hWref⟩ := href U hU; obtain ⟨Y, hY, hres⟩ := h W hWmem
  rcases hres with hgam | ⟨n₀, hn₀⟩
  · have hG := (mem_gammaCoversIn_iff.mp hgam).2
    obtain ⟨φ, y, hφmono, hyinj, hymem⟩ := exists_strictMono_injective_of_infinite_iUnion
      (Y := fun n ↦ {⋃₀ Y n}) (fun _ ↦ Set.finite_singleton _)
      (by rw [Set.iUnion_singleton_eq_range]; exact (isGammaCover_iff.mp hG).2.1)
    have hy_eq : ∀ n, y n = ⋃₀ Y (φ n) := fun n ↦ Set.mem_singleton_iff.mp (hymem n)
    choose V hVU hVfin hYV using fun n ↦
      lift_refinement_sUnion (hWref (hφmono.id_le n)) (hY (φ n)).1 (hY (φ n)).2
    exact ⟨V, fun n ↦ ⟨hVU n, hVfin n⟩, Or.inl fun x ↦ (eventually_mem_of_injective_sub_gamma hG
      hyinj (fun n ↦ ⟨φ n, (hy_eq n).symm⟩) x).mono fun n hx ↦ hYV n (hy_eq n ▸ hx)⟩
  · obtain ⟨V₀, hV₀s, hV₀f, hV₀c⟩ :=
      lift_refinement_sUnion (hWref (Nat.zero_le n₀)) (hY n₀).1 (hY n₀).2
    obtain ⟨V, hV, hres⟩ := hasUnionFinSelection_of_exists_finite_cover (𝒢 := ∅)
      ⟨0, V₀, hV₀s, hV₀f, Set.eq_univ_of_univ_subset (hn₀ ▸ hV₀c)⟩
    exact ⟨V, hV, hres.elim False.elim Or.inr⟩

private lemma hasUnionFinSelection_gamma_of_evt {Φ : Set (Set (Set X))}
    (h𝒜_union : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∪ V ∈ 𝒜) (hΦsub : Φ ⊆ omegaCoversIn 𝒜) (h : SeqUnionEvt Φ) :
    HasUnionFinSelection Φ (gammaCoversIn 𝒜) := fun U hU ↦ by
  obtain ⟨V, hV, hres⟩ := h U hU
  rcases hres with hevt | huniv
  · obtain ⟨V', hV', hVle, _⟩ :=
      padNonempty hV fun n ↦ (mem_omegaCoversIn_iff.mp (hΦsub (hU n))).2.infinite.nonempty
    refine ⟨V', fun n ↦ ⟨(hV' n).1, (hV' n).2.1⟩, ?_⟩
    by_cases hcov : ∃ n, ⋃₀ V' n = Set.univ
    · exact Or.inr hcov
    · push Not at hcov
      exact Or.inl (mem_gammaCoversIn_iff.mpr ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ sUnion_mem_of_union_closed
        h𝒜_union ((hV' n).1.trans (mem_omegaCoversIn_iff.mp (hΦsub (hU n))).1) (hV' n).2.1
        (hV' n).2.2, isGammaCover_range_of_eventually_mem hcov
          fun x ↦ (hevt x).mono fun n hx ↦ hVle n hx⟩)
  · exact ⟨V, hV, Or.inr huniv⟩

private lemma omega_sub_proper : omegaCoversIn 𝒜 ⊆ properCoversIn 𝒜 :=
  (omegaCoversIn_subset_largeCoversIn 𝒜).trans (largeCoversIn_subset_properCoversIn 𝒜)

private lemma gamma_sub_proper : gammaCoversIn 𝒜 ⊆ properCoversIn 𝒜 :=
  (gammaCoversIn_subset_omegaCoversIn 𝒜).trans omega_sub_proper

private lemma ref_omega (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜) : HasRefSeq (omegaCoversIn 𝒜) :=
  fun _ hU ↦ let ⟨W, hW, _, hR⟩ := exists_refining_seq_omegaCoversIn h𝒜 hU; ⟨W, hW, hR⟩

private lemma ref_cnt_omega (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜) :
    HasRefSeq (countableSubfamilies (omegaCoversIn 𝒜)) :=
  fun _ hU ↦ let ⟨W, hW, _, hR⟩ := exists_refining_seq_countable_omegaCoversIn h𝒜 hU; ⟨W, hW, hR⟩

private lemma ref_gamma (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜) : HasRefSeq (gammaCoversIn 𝒜) :=
  fun _ hU ↦ let ⟨W, hW, _, hR⟩ := exists_refining_seq_gammaCoversIn h𝒜 hU
    ⟨W, fun n ↦ (mem_countableSubfamilies_iff.mp (hW n)).1, hR⟩

private lemma ref_cnt_gamma (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜) :
    HasRefSeq (countableSubfamilies (gammaCoversIn 𝒜)) := fun _ hU ↦
  let ⟨W, hW, _, hR⟩ := exists_refining_seq_gammaCoversIn h𝒜 fun n ↦
    (mem_countableSubfamilies_iff.mp (hU n)).1; ⟨W, hW, hR⟩

section InterClosed
variable (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
include h𝒜

/-- Sequential characterization of $S_1(\Omega(\mathcal{A}), \Gamma(\mathcal{A}))$. -/
theorem hasSingleSelection_omegaCoversIn_gamma_iff_eventually_mem :
    HasSingleSelection (omegaCoversIn 𝒜) (gammaCoversIn 𝒜) ↔ ∀ U : ℕ → Set (Set X),
      (∀ n, U n ∈ omegaCoversIn 𝒜) → ∃ u : ℕ → Set X, (∀ n, u n ∈ U n) ∧
        ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ u n :=
  hasSingleSelection_gamma_iff_of_ref omega_sub_proper (ref_omega h𝒜)

/-- Sequential characterization of $S_1(\Omega_{\mathrm{cnt}}, \Gamma)$. -/
theorem hasSingleSelection_countable_omegaCoversIn_gamma_iff_eventually_mem :
    HasSingleSelection (countableSubfamilies (omegaCoversIn 𝒜)) (gammaCoversIn 𝒜) ↔
      ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ countableSubfamilies (omegaCoversIn 𝒜)) →
        ∃ u : ℕ → Set X, (∀ n, u n ∈ U n) ∧ ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ u n :=
  hasSingleSelection_gamma_iff_of_ref ((countableSubfamilies_subset _).trans omega_sub_proper)
    (ref_cnt_omega h𝒜)

/-- Sequential characterization of $S_1(\Gamma(\mathcal{A}), \Gamma(\mathcal{A}))$. -/
theorem hasSingleSelection_gammaCoversIn_gamma_iff_eventually_mem :
    HasSingleSelection (gammaCoversIn 𝒜) (gammaCoversIn 𝒜) ↔ ∀ U : ℕ → Set (Set X),
      (∀ n, U n ∈ gammaCoversIn 𝒜) → ∃ u : ℕ → Set X, (∀ n, u n ∈ U n) ∧
        ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ u n :=
  hasSingleSelection_gamma_iff_of_ref gamma_sub_proper (ref_gamma h𝒜)

/-- Sequential characterization of $S_1(\Gamma_{\mathrm{cnt}}, \Gamma)$. -/
theorem hasSingleSelection_countable_gammaCoversIn_gamma_iff_eventually_mem :
    HasSingleSelection (countableSubfamilies (gammaCoversIn 𝒜)) (gammaCoversIn 𝒜) ↔
      ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ countableSubfamilies (gammaCoversIn 𝒜)) →
        ∃ u : ℕ → Set X, (∀ n, u n ∈ U n) ∧ ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ u n :=
  hasSingleSelection_gamma_iff_of_ref ((countableSubfamilies_subset _).trans gamma_sub_proper)
    (ref_cnt_gamma h𝒜)

/-- Sequential characterization of $S_{\mathrm{fin}}(\Omega, \Gamma)$ with nonempty selections. -/
theorem hasFinSelection_omegaCoversIn_gamma_iff_eventually_mem :
    HasFinSelection (omegaCoversIn 𝒜) (gammaCoversIn 𝒜) ↔ ∀ U : ℕ → Set (Set X),
      (∀ n, U n ∈ omegaCoversIn 𝒜) → ∃ V : ℕ → Set (Set X),
        (∀ n, V n ⊆ U n ∧ (V n).Finite ∧ (V n).Nonempty) ∧
        ∀ x : X, ∀ᶠ n in Filter.atTop, ∀ W ∈ V n, x ∈ W :=
  (hasFinSelection_gamma_iff_both omega_sub_proper (ref_omega h𝒜)).1

/-- Sequential characterization of $S_{\mathrm{fin}}(\Gamma, \Gamma)$ with nonempty selections. -/
theorem hasFinSelection_gammaCoversIn_gamma_iff_eventually_mem :
    HasFinSelection (gammaCoversIn 𝒜) (gammaCoversIn 𝒜) ↔ ∀ U : ℕ → Set (Set X),
      (∀ n, U n ∈ gammaCoversIn 𝒜) → ∃ V : ℕ → Set (Set X),
        (∀ n, V n ⊆ U n ∧ (V n).Finite ∧ (V n).Nonempty) ∧
        ∀ x : X, ∀ᶠ n in Filter.atTop, ∀ W ∈ V n, x ∈ W :=
  (hasFinSelection_gamma_iff_both gamma_sub_proper (ref_gamma h𝒜)).1

/-- Sequential characterization of $S_{\mathrm{fin}}(\Omega, \Gamma)$ (infinitely nonempty). -/
theorem hasFinSelection_omegaCoversIn_gamma_iff_infinite_nonempty_eventually_mem :
    HasFinSelection (omegaCoversIn 𝒜) (gammaCoversIn 𝒜) ↔ ∀ U : ℕ → Set (Set X),
      (∀ n, U n ∈ omegaCoversIn 𝒜) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
        {n : ℕ | (V n).Nonempty}.Infinite ∧ ∀ x : X, ∀ᶠ n in Filter.atTop, ∀ W ∈ V n, x ∈ W :=
  (hasFinSelection_gamma_iff_both omega_sub_proper (ref_omega h𝒜)).2

/-- Sequential characterization of $S_{\mathrm{fin}}(\Gamma, \Gamma)$ (infinitely nonempty). -/
theorem hasFinSelection_gammaCoversIn_gamma_iff_infinite_nonempty_eventually_mem :
    HasFinSelection (gammaCoversIn 𝒜) (gammaCoversIn 𝒜) ↔ ∀ U : ℕ → Set (Set X),
      (∀ n, U n ∈ gammaCoversIn 𝒜) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
        {n : ℕ | (V n).Nonempty}.Infinite ∧ ∀ x : X, ∀ᶠ n in Filter.atTop, ∀ W ∈ V n, x ∈ W :=
  (hasFinSelection_gamma_iff_both gamma_sub_proper (ref_gamma h𝒜)).2

/-- Forward sequential implication for $U_{\mathrm{fin}}(\Omega, \Gamma)$. -/
theorem hasUnionFinSelection_omegaCoversIn_gamma_implies_eventually_mem
    (h : HasUnionFinSelection (omegaCoversIn 𝒜) (gammaCoversIn 𝒜)) : ∀ U : ℕ → Set (Set X),
    (∀ n, U n ∈ omegaCoversIn 𝒜) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
      ((∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ V n) ∨ ∃ n, ⋃₀ V n = Set.univ) :=
  hasUnionFinSelection_gamma_implies_of_ref (ref_omega h𝒜) h

/-- Forward sequential implication for $U_{\mathrm{fin}}(\Gamma, \Gamma)$. -/
theorem hasUnionFinSelection_gammaCoversIn_gamma_implies_eventually_mem
    (h : HasUnionFinSelection (gammaCoversIn 𝒜) (gammaCoversIn 𝒜)) : ∀ U : ℕ → Set (Set X),
    (∀ n, U n ∈ gammaCoversIn 𝒜) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
      ((∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ V n) ∨ ∃ n, ⋃₀ V n = Set.univ) :=
  hasUnionFinSelection_gamma_implies_of_ref (ref_gamma h𝒜) h

section InterUnionClosed
variable (h𝒜_union : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∪ V ∈ 𝒜)
include h𝒜_union

/-- Full sequential equivalence for $U_{\mathrm{fin}}(\Omega, \Gamma)$. -/
theorem hasUnionFinSelection_omegaCoversIn_gamma_iff_eventually_mem :
    HasUnionFinSelection (omegaCoversIn 𝒜) (gammaCoversIn 𝒜) ↔ ∀ U : ℕ → Set (Set X),
      (∀ n, U n ∈ omegaCoversIn 𝒜) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
        ((∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ V n) ∨ ∃ n, ⋃₀ V n = Set.univ) :=
  ⟨hasUnionFinSelection_omegaCoversIn_gamma_implies_eventually_mem h𝒜,
    hasUnionFinSelection_gamma_of_evt h𝒜_union Set.Subset.rfl⟩

/-- Countable-input sequential equivalence for $U_{\mathrm{fin}}(\Omega_{\mathrm{cnt}}, \Gamma)$. -/
theorem hasUnionFinSelection_countable_omegaCoversIn_gamma_iff_eventually_mem :
    HasUnionFinSelection (countableSubfamilies (omegaCoversIn 𝒜)) (gammaCoversIn 𝒜) ↔
      ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ countableSubfamilies (omegaCoversIn 𝒜)) →
        ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
          ((∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ V n) ∨ ∃ n, ⋃₀ V n = Set.univ) :=
  ⟨hasUnionFinSelection_gamma_implies_of_ref (ref_cnt_omega h𝒜),
    hasUnionFinSelection_gamma_of_evt h𝒜_union (countableSubfamilies_subset _)⟩

/-- Full sequential equivalence for $U_{\mathrm{fin}}(\Gamma, \Gamma)$. -/
theorem hasUnionFinSelection_gammaCoversIn_gamma_iff_eventually_mem :
    HasUnionFinSelection (gammaCoversIn 𝒜) (gammaCoversIn 𝒜) ↔ ∀ U : ℕ → Set (Set X),
      (∀ n, U n ∈ gammaCoversIn 𝒜) → ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
        ((∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ V n) ∨ ∃ n, ⋃₀ V n = Set.univ) :=
  ⟨hasUnionFinSelection_gammaCoversIn_gamma_implies_eventually_mem h𝒜,
    hasUnionFinSelection_gamma_of_evt h𝒜_union (gammaCoversIn_subset_omegaCoversIn 𝒜)⟩

/-- Countable-input sequential equivalence for $U_{\mathrm{fin}}(\Gamma_{\mathrm{cnt}}, \Gamma)$. -/
theorem hasUnionFinSelection_countable_gammaCoversIn_gamma_iff_eventually_mem :
    HasUnionFinSelection (countableSubfamilies (gammaCoversIn 𝒜)) (gammaCoversIn 𝒜) ↔
      ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ countableSubfamilies (gammaCoversIn 𝒜)) →
        ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
          ((∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ V n) ∨ ∃ n, ⋃₀ V n = Set.univ) :=
  ⟨hasUnionFinSelection_gamma_implies_of_ref (ref_cnt_gamma h𝒜),
    hasUnionFinSelection_gamma_of_evt h𝒜_union
      ((countableSubfamilies_subset _).trans (gammaCoversIn_subset_omegaCoversIn 𝒜))⟩
end InterUnionClosed
end InterClosed
end GammaSequential

/-! ### Structural equivalences among $S_1$, $S_{\mathrm{fin}}$, and $U_{\mathrm{fin}}$ -/
section StructuralEquivalences
variable {X : Type*} {𝒜 : Set (Set X)}

/-- $S_{\mathrm{fin}}(\Omega, \Gamma) \iff S_1(\Omega, \Gamma)$ under intersection closure. -/
theorem hasFinSelection_omegaCoversIn_gamma_iff_hasSingleSelection
    (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜) : HasFinSelection (omegaCoversIn 𝒜) (gammaCoversIn 𝒜) ↔
      HasSingleSelection (omegaCoversIn 𝒜) (gammaCoversIn 𝒜) :=
  ⟨fun h ↦ (hasSingleSelection_omegaCoversIn_gamma_iff_eventually_mem h𝒜).mpr
    (hasFinSelection_gamma_implies_single_evt (ref_omega h𝒜) h), HasSingleSelection.hasFinSelection⟩

/-- $S_{\mathrm{fin}}(\Gamma, \Gamma) \iff S_1(\Gamma, \Gamma)$ under intersection closure. -/
theorem hasFinSelection_gammaCoversIn_gamma_iff_hasSingleSelection
    (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜) : HasFinSelection (gammaCoversIn 𝒜) (gammaCoversIn 𝒜) ↔
      HasSingleSelection (gammaCoversIn 𝒜) (gammaCoversIn 𝒜) :=
  ⟨fun h ↦ (hasSingleSelection_gammaCoversIn_gamma_iff_eventually_mem h𝒜).mpr
    (hasFinSelection_gamma_implies_single_evt (ref_gamma h𝒜) h), HasSingleSelection.hasFinSelection⟩

/-- Under binary union closure, $S_{\mathrm{fin}}(\mathcal{F}, \mathcal{O})$ implies
$U_{\mathrm{fin}}(\mathcal{F}, \mathcal{O})$ for $\mathcal{F} \subseteq \mathcal{O}$. -/
theorem HasFinSelection.hasUnionFinSelection_properCoversIn {ℱ : Set (Set (Set X))}
    (h𝒜_union : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∪ V ∈ 𝒜) (hℱ : ℱ ⊆ properCoversIn 𝒜)
    (h : HasFinSelection ℱ (properCoversIn 𝒜)) : HasUnionFinSelection ℱ (properCoversIn 𝒜) :=
  fun U hU ↦ by
    by_cases hX : Nonempty X
    · obtain ⟨V, hV, hcov⟩ := h U hU
      obtain ⟨V', hV', _, hV'eq⟩ := padNonempty hV fun n ↦
        let ⟨x⟩ := hX; let ⟨W, hW, _⟩ := (mem_properCoversIn_iff.mp (hℱ (hU n))).2.exists_mem x
        ⟨W, hW⟩
      refine ⟨V', fun n ↦ ⟨(hV' n).1, (hV' n).2.1⟩, ?_⟩
      by_cases huniv : ∃ n, ⋃₀ V' n = Set.univ
      · exact Or.inr huniv
      · push Not at huniv
        exact Or.inl (mem_properCoversIn_iff.mpr ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ sUnion_mem_of_union_closed
          h𝒜_union ((hV' n).1.trans (mem_properCoversIn_iff.mp (hℱ (hU n))).1) (hV' n).2.1
          (hV' n).2.2, isProperCover_iff.mpr ⟨Set.eq_univ_iff_forall.mpr fun x ↦
            let ⟨W, hW, hxW⟩ := (mem_properCoversIn_iff.mp hcov).2.exists_mem x
            let ⟨n, hn⟩ := Set.mem_iUnion.mp hW
            Set.mem_sUnion.mpr ⟨⋃₀ V' n, ⟨n, rfl⟩,
              Set.mem_sUnion.mpr ⟨W, (hV'eq n ⟨W, hn⟩).symm ▸ hn, hxW⟩⟩, fun ⟨n, hn⟩ ↦ huniv n hn⟩⟩)
    · exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨Set.empty_subset _, Set.finite_empty⟩,
        Or.inr ⟨0, Set.eq_univ_iff_forall.mpr fun x ↦ (hX ⟨x⟩).elim⟩⟩

/-- For $\mathcal{F} \subseteq \mathcal{O}$, $U_{\mathrm{fin}}(\mathcal{F}, \mathcal{O})$ implies
$S_{\mathrm{fin}}(\mathcal{F}, \mathcal{O})$. -/
theorem HasUnionFinSelection.hasFinSelection_properCoversIn {ℱ : Set (Set (Set X))}
    (hℱ : ℱ ⊆ properCoversIn 𝒜) (h : HasUnionFinSelection ℱ (properCoversIn 𝒜)) :
    HasFinSelection ℱ (properCoversIn 𝒜) := fun U hU ↦
  let ⟨V, hV, hres⟩ := h U hU
  ⟨V, hV, mem_properCoversIn_iff.mpr
    ⟨Set.iUnion_subset fun n ↦ (hV n).1.trans (mem_properCoversIn_iff.mp (hℱ (hU n))).1,
      isProperCover_iff.mpr ⟨Set.eq_univ_iff_forall.mpr fun x ↦ hres.elim
        (fun hcov ↦ let ⟨_, ⟨n, rfl⟩, hx⟩ := (mem_properCoversIn_iff.mp hcov).2.exists_mem x
          let ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hx
          Set.mem_sUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨n, hW⟩, hxW⟩)
        fun ⟨n, hn⟩ ↦ let ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp (hn.symm ▸ Set.mem_univ x)
          Set.mem_sUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨n, hW⟩, hxW⟩,
        fun hu ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hu
          (isProperCover_iff.mp (mem_properCoversIn_iff.mp (hℱ (hU n))).2).2 ((hV n).1 hn)⟩⟩⟩

/-- Under binary union closure, $S_{\mathrm{fin}}(\Gamma, \mathcal{O}) \iff
U_{\mathrm{fin}}(\Gamma, \mathcal{O})$. -/
theorem hasFinSelection_gammaCoversIn_proper_iff_hasUnionFinSelection
    (h𝒜_union : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∪ V ∈ 𝒜) :
    HasFinSelection (gammaCoversIn 𝒜) (properCoversIn 𝒜) ↔
      HasUnionFinSelection (gammaCoversIn 𝒜) (properCoversIn 𝒜) :=
  ⟨HasFinSelection.hasUnionFinSelection_properCoversIn h𝒜_union gamma_sub_proper,
    HasUnionFinSelection.hasFinSelection_properCoversIn gamma_sub_proper⟩

private lemma lift_finite_sUnion {U V' : Set (Set X)} (hV'fin : V'.Finite)
    (hch : ∀ W ∈ V', ∃ F ⊆ U, F.Finite ∧ ⋃₀ F = W) : ∃ V ⊆ U, V.Finite ∧ ⋃₀ V = ⋃₀ V' := by
  classical
  choose F hFsub hFfin hFcov using fun W : V' ↦ hch W.val W.property
  refine ⟨⋃ W : V', F W, Set.iUnion_subset hFsub,
    have : Finite V' := hV'fin.to_subtype; Set.finite_iUnion hFfin, ?_⟩
  rw [Set.sUnion_iUnion]; ext x; simp only [Set.mem_iUnion, Set.mem_sUnion, Subtype.exists]
  refine ⟨fun ⟨W, hW, hx⟩ ↦ ⟨W, hW, ?_⟩, fun ⟨W, hW, hx⟩ ↦ ⟨W, hW, ?_⟩⟩
  · have hc : ⋃₀ F ⟨W, hW⟩ = W := hFcov ⟨W, hW⟩; exact hc ▸ Set.mem_sUnion.mpr hx
  · have hc : ⋃₀ F ⟨W, hW⟩ = W := hFcov ⟨W, hW⟩; exact Set.mem_sUnion.mp (hc.symm ▸ hx)

private lemma nonempty_of_no_finite_cover {U : ℕ → Set (Set X)}
    (hex : ∀ n, ∀ F ⊆ U n, F.Finite → ⋃₀ F ≠ Set.univ) : Nonempty X :=
  by_contra fun hne ↦ hex 0 ∅ (Set.empty_subset _) Set.finite_empty
    (Set.eq_univ_iff_forall.mpr fun x ↦ (hne ⟨x⟩).elim)

/-- Under binary union closure, $U_{\mathrm{fin}}(\mathcal{O}, \Psi) \iff
U_{\mathrm{fin}}(\Omega, \Psi)$ for every target $\Psi$. -/
theorem hasUnionFinSelection_properCoversIn_iff_omegaCoversIn
    (h𝒜_union : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∪ V ∈ 𝒜) (Ψ : Set (Set (Set X))) :
    HasUnionFinSelection (properCoversIn 𝒜) Ψ ↔ HasUnionFinSelection (omegaCoversIn 𝒜) Ψ := by
  refine ⟨fun h ↦ h.mono omega_sub_proper Set.Subset.rfl, fun h U hU ↦ ?_⟩
  classical
  by_cases hex : ∃ n, ∃ F ⊆ U n, F.Finite ∧ ⋃₀ F = Set.univ
  · exact hasUnionFinSelection_of_exists_finite_cover hex
  push Not at hex; have hneX := nonempty_of_no_finite_cover hex
  let U' : ℕ → Set (Set X) := fun n ↦ {W | ∃ F ⊆ U n, F.Finite ∧ F.Nonempty ∧ ⋃₀ F = W}
  obtain ⟨V', hV', hres⟩ := h U' fun n ↦ mem_omegaCoversIn_iff.mpr
    ⟨fun _ ⟨F, hFs, hFf, hFn, hFc⟩ ↦ hFc ▸ sUnion_mem_of_union_closed h𝒜_union
        (hFs.trans (mem_properCoversIn_iff.mp (hU n)).1) hFf hFn,
      isOmegaCover_iff_isUnrestrictedOmegaCover.mpr ⟨isUnrestrictedOmegaCover_iff.mpr fun A ↦ by
        by_cases hA : A.Nonempty
        · choose f hfU hxf using fun x : X ↦ (mem_properCoversIn_iff.mp (hU n)).2.exists_mem x
          exact ⟨⋃₀ (f '' (A : Set X)), ⟨f '' (A : Set X), fun _ ⟨x, _, hx⟩ ↦ hx ▸ hfU x,
            A.finite_toSet.image f, (Finset.coe_nonempty.mpr hA).image f, rfl⟩,
            fun x hx ↦ Set.mem_sUnion.mpr ⟨f x, ⟨x, hx, rfl⟩, hxf x⟩⟩
        · let ⟨x₀⟩ := hneX; let ⟨W, hW, _⟩ := (mem_properCoversIn_iff.mp (hU n)).2.exists_mem x₀
          exact ⟨W, ⟨{W}, Set.singleton_subset_iff.mpr hW, Set.finite_singleton W,
            Set.singleton_nonempty W, Set.sUnion_singleton W⟩,
            by simp [Finset.not_nonempty_iff_eq_empty.mp hA]⟩,
        fun ⟨F, hFs, hFf, _, hFc⟩ ↦ hex n F hFs hFf hFc⟩⟩
  choose V hVsub hVfin hVeq using fun n ↦ lift_finite_sUnion (hV' n).2 fun W hW ↦
    let ⟨F, hFs, hFf, _, hFc⟩ := (hV' n).1 hW; ⟨F, hFs, hFf, hFc⟩
  exact ⟨V, fun n ↦ ⟨hVsub n, hVfin n⟩, by simpa only [hVeq] using hres⟩

/-- Under binary union closure, $U_{\mathrm{fin}}(\mathcal{O}_{\mathrm{cnt}}, \Psi)
\iff U_{\mathrm{fin}}(\Gamma, \Psi)$ for every target $\Psi$. -/
theorem hasUnionFinSelection_countable_properCoversIn_iff_gammaCoversIn
    (h𝒜_union : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∪ V ∈ 𝒜) (Ψ : Set (Set (Set X))) :
    HasUnionFinSelection (countableSubfamilies (properCoversIn 𝒜)) Ψ ↔
      HasUnionFinSelection (gammaCoversIn 𝒜) Ψ := by
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · choose U' hU'mem hU'sub using fun n ↦ show
        ∃ U' ∈ countableSubfamilies (properCoversIn 𝒜), U' ⊆ U n from
      let hUn := mem_gammaCoversIn_iff.mp (hU n)
      let ⟨U', hU'sub, hU'cnt, hU'gam⟩ := hUn.2.exists_countable_subset
      ⟨U', mem_countableSubfamilies_iff.mpr ⟨mem_properCoversIn_iff.mpr
        ⟨hU'sub.trans hUn.1, hU'gam.isOmegaCover.isLargeCover.isProperCover⟩, hU'cnt⟩, hU'sub⟩
    obtain ⟨V, hV, hres⟩ := h U' hU'mem
    exact ⟨V, fun n ↦ ⟨(hV n).1.trans (hU'sub n), (hV n).2⟩, hres⟩
  · classical
    by_cases hex : ∃ n, ∃ F ⊆ U n, F.Finite ∧ ⋃₀ F = Set.univ
    · exact hasUnionFinSelection_of_exists_finite_cover hex
    push Not at hex; have hneX := nonempty_of_no_finite_cover hex
    choose u hu using fun n ↦ show ∃ u : ℕ → Set X, U n = Set.range u from
      let ⟨x₀⟩ := hneX; let hUn := mem_countableSubfamilies_iff.mp (hU n)
      let ⟨W, hW, _⟩ := (mem_properCoversIn_iff.mp hUn.1).2.exists_mem x₀
      hUn.2.exists_eq_range ⟨W, hW⟩
    let G : ℕ → ℕ → Set X := fun n k ↦ ⋃ i ≤ k, u n i
    have hGs : ∀ n k, G n k = ⋃₀ (u n '' Set.Iic k) := fun n k ↦ by ext x; simp [G]
    obtain ⟨V', hV', hres⟩ := h (fun n ↦ Set.range (G n)) fun n ↦ by
      have hUn := mem_properCoversIn_iff.mp (mem_countableSubfamilies_iff.mp (hU n)).1
      refine mem_gammaCoversIn_iff.mpr ⟨fun _ ⟨k, hk⟩ ↦ hk ▸ (hGs n k).symm ▸
        sUnion_mem_of_union_closed h𝒜_union (fun _ ⟨i, _, hi⟩ ↦ hUn.1 (hu n ▸ ⟨i, hi⟩))
          ((Set.finite_Iic k).image (u n)) ⟨u n 0, 0, Nat.zero_le k, rfl⟩,
        isGammaCover_range_of_eventually_mem (fun k hEq ↦ hex n (u n '' Set.Iic k)
          (fun _ ⟨i, _, hi⟩ ↦ hu n ▸ ⟨i, hi⟩) ((Set.finite_Iic k).image (u n))
          ((hGs n k).symm.trans hEq)) fun x ↦ ?_⟩
      obtain ⟨W, hW, hxW⟩ := hUn.2.exists_mem x; rw [hu n] at hW; rcases hW with ⟨k₀, rfl⟩
      exact Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ Set.mem_iUnion₂.mpr ⟨k₀, hk, hxW⟩⟩
    choose V hVsub hVfin hVeq using fun n ↦ lift_finite_sUnion (U := U n) (hV' n).2 fun W hW ↦ by
      rcases (hV' n).1 hW with ⟨k, rfl⟩
      exact ⟨u n '' Set.Iic k, fun _ ⟨i, _, hi⟩ ↦ by rw [hu n]; exact ⟨i, hi⟩,
        (Set.finite_Iic k).image (u n), (hGs n k).symm⟩
    exact ⟨V, fun n ↦ ⟨hVsub n, hVfin n⟩, by simpa only [hVeq] using hres⟩
end StructuralEquivalences

/-! ### Countably compact non-compact separation via punctured $\beta\mathbb{N}$ -/
section CountablyCompactSeparation

/-- Every countably compact space satisfies $U_{\mathrm{fin}}(\Gamma(X), \Psi)$ for every $\Psi$.
-/
theorem CountablyCompactSpace.hasUnionFinSelection_gammaOpenCovers {X : Type*}
    [TopologicalSpace X] [CountablyCompactSpace X] (Ψ : Set (Set (Set X))) :
    HasUnionFinSelection (gammaOpenCovers X) Ψ := fun U hU ↦ by
  have hU0 := mem_gammaOpenCovers_iff.mp (hU 0)
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱gam⟩ := hU0.2.exists_countable_subset
  obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.elim_finite_subcover_image h𝒱cnt
      (fun W hW ↦ hU0.1 W (h𝒱sub hW))
      (by rw [← Set.sUnion_eq_biUnion, (isProperCover_iff.mp (isGammaCover_iff.mp h𝒱gam).1).1])
  exact hasUnionFinSelection_of_exists_finite_cover
    ⟨0, F, hFsub.trans h𝒱sub, hFfin, Set.eq_univ_of_univ_subset (Set.sUnion_eq_biUnion ▸ hFcov)⟩

/-- Every countably compact space satisfies $U_{\mathrm{fin}}(\Gamma(X), \Gamma(X))$. -/
theorem CountablyCompactSpace.hasUnionFinSelection_gammaOpenCovers_gamma {X : Type*}
    [TopologicalSpace X] [CountablyCompactSpace X] :
    HasUnionFinSelection (gammaOpenCovers X) (gammaOpenCovers X) :=
  CountablyCompactSpace.hasUnionFinSelection_gammaOpenCovers (gammaOpenCovers X)

/-- No non-compact countably compact space satisfies $U_{\mathrm{fin}}(\mathcal{O}, \mathcal{O})$.
-/
theorem not_hasUnionFinSelection_properOpenCovers_of_not_compactSpace {X : Type*}
    [TopologicalSpace X] [CountablyCompactSpace X] (hnc : ¬ CompactSpace X) :
    ¬ HasUnionFinSelection (properOpenCovers X) (properOpenCovers X) := fun h ↦ by
  have hnc_univ : ¬ IsCompact (Set.univ : Set X) := fun hc ↦ hnc ⟨hc⟩
  rw [isCompact_iff_finite_subcover] at hnc_univ; push Not at hnc_univ
  obtain ⟨ι, U, hUo, hUcov, hUnofin⟩ := hnc_univ
  let 𝒰 : Set (Set X) := Set.range U
  have h𝒰open : ∀ W ∈ 𝒰, IsOpen W := fun _ ⟨i, hi⟩ ↦ hi ▸ hUo i
  have h𝒰nofin : ∀ F ⊆ 𝒰, F.Finite → ⋃₀ F ≠ Set.univ := fun F hFsub hFfin hFcov ↦ by
    classical
    choose idx hidx using fun W : F ↦ hFsub W.property
    refine hUnofin (hFfin.toFinset.attach.image fun W ↦ idx ⟨W.val, hFfin.mem_toFinset.mp
        W.property⟩)
      fun x _ ↦ ?_
    rcases Set.mem_sUnion.mp (hFcov.symm ▸ Set.mem_univ x) with ⟨W, hW, hxW⟩
    exact Set.mem_biUnion (Finset.mem_image.mpr
      ⟨⟨W, hFfin.mem_toFinset.mpr hW⟩, Finset.mem_attach _ _, rfl⟩) (by rwa [hidx ⟨W, hW⟩])
  obtain ⟨V, hV, hres⟩ := h (fun _ ↦ 𝒰) fun _ ↦ mem_properOpenCovers_iff.mpr
    ⟨h𝒰open, isProperCover_iff.mpr ⟨Set.eq_univ_of_univ_subset (by simpa [𝒰] using hUcov),
      fun hu ↦ h𝒰nofin {Set.univ} (Set.singleton_subset_iff.mpr hu) (Set.finite_singleton _)
        (Set.sUnion_singleton _)⟩⟩
  rcases hres with hcov | ⟨n, hn⟩
  · obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
      CountablyCompactSpace.isCountablyCompact_univ.elim_finite_subcover_image
        (Set.countable_iUnion fun n ↦ (hV n).2.countable)
        (fun W hW ↦ h𝒰open W ((Set.iUnion_subset fun n ↦ (hV n).1) hW)) fun x _ ↦
          let ⟨_, ⟨n, rfl⟩, hx⟩ := (mem_properOpenCovers_iff.mp hcov).2.exists_mem x
          let ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hx
          Set.mem_biUnion (Set.mem_iUnion.mpr ⟨n, hW⟩) hxW
    exact h𝒰nofin F (hFsub.trans (Set.iUnion_subset fun n ↦ (hV n).1)) hFfin
      (Set.eq_univ_of_univ_subset (Set.sUnion_eq_biUnion ▸ hFcov))
  · exact h𝒰nofin (V n) (hV n).1 (hV n).2 hn

/-- The punctured Stone--Čech compactification $\beta\mathbb{N} \setminus \{p\}$ of $\mathbb{N}$. -/
abbrev PuncturedUltrafilterNat (p : Ultrafilter ℕ) : Type := {u : Ultrafilter ℕ // u ≠ p}

/-- Removing a non-principal ultrafilter from $\beta\mathbb{N}$ leaves an infinite space. -/
theorem infinite_puncturedUltrafilterNat {p : Ultrafilter ℕ} (hp : ∀ n : ℕ, p ≠ pure n) :
    Infinite (PuncturedUltrafilterNat p) :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨pure n, (hp n).symm⟩ : PuncturedUltrafilterNat p))
    fun _ _ h ↦ Ultrafilter.pure_injective (congrArg Subtype.val h)

/-- Every punctured Stone--Čech space $\beta\mathbb{N} \setminus \{p\}$ is zero-dimensional. -/
theorem zeroDimensionalSpace_puncturedUltrafilterNat (p : Ultrafilter ℕ) :
    ZeroDimensionalSpace (PuncturedUltrafilterNat p) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (ultrafilterBasis_is_basis.induced (Subtype.val : PuncturedUltrafilterNat p → Ultrafilter ℕ))
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact IsClopen.preimage ⟨ultrafilter_isClosed_basic s, ultrafilter_isOpen_basic s⟩
    continuous_subtypeVal

/-- Removing a non-principal ultrafilter from $\beta\mathbb{N}$ yields a non-compact space. -/
theorem not_compactSpace_puncturedUltrafilterNat {p : Ultrafilter ℕ} (hp : ∀ n : ℕ, p ≠ pure n) :
    ¬ CompactSpace (PuncturedUltrafilterNat p) := fun _ ↦ by
  have hcl : IsClosed ({p}ᶜ : Set (Ultrafilter ℕ)) :=
    (show Set.range (Subtype.val : PuncturedUltrafilterNat p → Ultrafilter ℕ) = {p}ᶜ by
      ext u; simp) ▸ (isCompact_range continuous_subtypeVal).isClosed
  obtain ⟨n, hn⟩ := denseRange_pure.exists_mem_open
    (by simpa only [compl_compl] using hcl.isOpen_compl) (Set.singleton_nonempty p)
  exact hp n (Set.mem_singleton_iff.mp hn).symm

/-- Every punctured Stone--Čech space $\beta\mathbb{N} \setminus \{p\}$ is countably compact. -/
theorem countablyCompactSpace_puncturedUltrafilterNat (p : Ultrafilter ℕ) :
    CountablyCompactSpace (PuncturedUltrafilterNat p) := by
  change CountablyCompactSpace ({p}ᶜ : Set (Ultrafilter ℕ))
  rw [← isCountablyCompact_iff_countablyCompactSpace]
  refine isCountablyCompact_iff_seq_clusterPt.mpr fun u hu ↦ by_contra fun hno ↦ ?_
  push Not at hno; obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hu
  let v : ℕ → Ultrafilter ℕ := fun n ↦ u (n + N₀)
  have hv_ne : ∀ n, v n ≠ p := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hv_tendsto : Filter.Tendsto v Filter.atTop (nhds p) := tendsto_nhds.mpr fun V hVo hpV ↦
    by_contra fun hnot ↦ by
      have : Filter.NeBot (Filter.map v Filter.atTop ⊓ Filter.principal Vᶜ) :=
        Filter.neBot_iff.mpr fun hbot ↦ by
          rw [Filter.inf_principal_eq_bot] at hbot
          exact hnot (by simpa [Filter.mem_map] using hbot)
      obtain ⟨q, hqV, hqcl⟩ := hVo.isClosed_compl.isCompact
        (f := Filter.map v Filter.atTop ⊓ Filter.principal Vᶜ) inf_le_right
      have hcl_v : MapClusterPt q Filter.atTop v := hqcl.mono inf_le_left
      exact hno q (fun hEq ↦ hqV (hEq ▸ hpV)) (hcl_v.of_comp (Filter.tendsto_add_atTop_nat N₀))
  have hstep : ∀ (n : ℕ) (S : Set ℕ), S ∉ p →
      ∃ m > n, ∃ D : Set ℕ, D ∈ v m ∧ D ∉ p ∧ Disjoint D S := fun n S hSp ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hv_tendsto.eventually
      ((ultrafilter_isOpen_basic Sᶜ).mem_nhds (Ultrafilter.compl_mem_iff_notMem.mpr hSp)))
    obtain ⟨A, hAvm, hAp⟩ : ∃ A : Set ℕ, A ∈ v (max N (n + 1)) ∧ A ∉ p := by
      by_contra hall; push Not at hall; exact hv_ne _ (Ultrafilter.coe_le_coe.mp hall).symm
    exact ⟨max N (n + 1), lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right N (n + 1)), A ∩ Sᶜ,
      Filter.inter_mem hAvm (hN _ (le_max_left N (n + 1))),
      fun hD ↦ hAp (Filter.mem_of_superset hD Set.inter_subset_left),
      Set.disjoint_left.mpr fun _ hx hS ↦ hx.2 hS⟩
  obtain ⟨m₀, _, D₀, hD₀v, hD₀p, _⟩ := hstep 0 ∅ Ultrafilter.empty_notMem
  choose nextM hgt nextD hmem hnotp hdisj using hstep
  let St := {t : ℕ × Set ℕ × Set ℕ // t.2.1 ∈ v t.1 ∧ t.2.2 ∉ p ∧ t.2.1 ⊆ t.2.2}
  let build : ℕ → St := Nat.rec ⟨(m₀, D₀, D₀), hD₀v, hD₀p, Set.Subset.rfl⟩ fun _ s ↦
    ⟨(nextM s.val.1 s.val.2.2 s.property.2.1, nextD s.val.1 s.val.2.2 s.property.2.1,
      s.val.2.2 ∪ nextD s.val.1 s.val.2.2 s.property.2.1), hmem _ _ s.property.2.1,
      fun hun ↦ (Ultrafilter.union_mem_iff.mp hun).elim s.property.2.1 (hnotp _ _ s.property.2.1),
      Set.subset_union_right⟩
  have hφ : StrictMono (fun k ↦ (build k).val.1) :=
    strictMono_nat_of_lt_succ fun k ↦ hgt _ _ (build k).property.2.1
  have hU : Monotone (fun k ↦ (build k).val.2.2) :=
    monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left
  have hD : Pairwise fun i j ↦ Disjoint (build i).val.2.1 (build j).val.2.1 := by
    intro i j hij; wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt)
    exact (hdisj (build k).val.1 (build k).val.2.2 (build k).property.2.1).symm.mono_left
      ((build i).property.2.2.trans (hU (Nat.lt_succ_iff.mp hlt)))
  let E : ℕ → Set ℕ := fun r ↦ ⋃ k, (build (2 * k + r)).val.2.1
  have hnot_both : E 0 ∉ p ∨ E 1 ∉ p := by_contra fun hboth ↦ by
    push Not at hboth
    have hEd : Disjoint (E 0) (E 1) := Set.disjoint_left.mpr fun _ hxe hxo ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.mp hxe; let ⟨j, hj⟩ := Set.mem_iUnion.mp hxo
      Set.disjoint_left.mp (hD (show 2 * i + 0 ≠ 2 * j + 1 by omega)) hi hj
    exact Ultrafilter.empty_notMem (hEd.inter_eq ▸ Filter.inter_mem hboth.1 hboth.2)
  have hcontra : ∀ r : ℕ, E r ∉ p → False := fun r hEp ↦ by
    have hψ : StrictMono (fun k ↦ (build (2 * k + r)).val.1) := hφ.comp fun _ _ h ↦ by omega
    obtain ⟨k, hk⟩ := (hv_tendsto.comp hψ.tendsto_atTop |>.eventually
      ((ultrafilter_isOpen_basic (E r)ᶜ).mem_nhds
        (Ultrafilter.compl_mem_iff_notMem.mpr hEp))).exists
    exact Ultrafilter.empty_notMem (Set.inter_compl_self (E r) ▸ Filter.inter_mem
      (Filter.mem_of_superset (build (2 * k + r)).property.1
        (Set.subset_iUnion (fun j ↦ (build (2 * j + r)).val.2.1) k)) hk)
  exact hnot_both.elim (hcontra 0) (hcontra 1)

/-- There exists an infinite zero-dimensional Hausdorff space satisfying
$U_{\mathrm{fin}}(\Gamma, \Gamma)$ but failing $U_{\mathrm{fin}}(\Omega, \mathcal{O})$. -/
theorem exists_infinite_t2_zeroDim_gamma_not_omega_unionFinSelection :
    ∃ (X : Type) (_ : TopologicalSpace X), Infinite X ∧ T2Space X ∧ ZeroDimensionalSpace X ∧
      HasUnionFinSelection (gammaOpenCovers X) (gammaOpenCovers X) ∧
      ¬ HasUnionFinSelection (omegaOpenCovers X) (properOpenCovers X) := by
  let p : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hp : ∀ n : ℕ, p ≠ pure n := fun n hEq ↦ Filter.notMem_hyperfilter_of_finite
    (Set.finite_singleton n) (by change {n} ∈ p; rw [hEq]; exact Set.mem_singleton n)
  let X := PuncturedUltrafilterNat p
  have : CountablyCompactSpace X := countablyCompactSpace_puncturedUltrafilterNat p
  refine ⟨X, inferInstance, infinite_puncturedUltrafilterNat hp, inferInstance,
    zeroDimensionalSpace_puncturedUltrafilterNat p,
    CountablyCompactSpace.hasUnionFinSelection_gammaOpenCovers_gamma, fun h ↦ ?_⟩
  rw [omegaOpenCovers_def] at h
  exact not_hasUnionFinSelection_properOpenCovers_of_not_compactSpace
    (not_compactSpace_puncturedUltrafilterNat hp) <| by
      rw [properOpenCovers_def]
      exact (hasUnionFinSelection_properCoversIn_iff_omegaCoversIn (𝒜 := {U : Set X | IsOpen U})
        (fun _ hU _ hV ↦ Set.mem_ofPred_eq.mpr
          ((Set.mem_ofPred_eq.mp hU).union (Set.mem_ofPred_eq.mp hV))) _).mpr
        (by rwa [← properOpenCovers_def])
end CountablyCompactSeparation

/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses

/-- Positive witness on $\mathbb{N}$: $S_1(\Gamma(\mathcal{P}(\mathbb{N})),
\Gamma(\mathcal{P}(\mathbb{N})))$ holds. -/
theorem hasSingleSelection_gammaCoversIn_univ_nat :
    HasSingleSelection (gammaCoversIn (Set.univ : Set (Set ℕ)))
      (gammaCoversIn (Set.univ : Set (Set ℕ))) := fun U hU ↦ by
  choose u hu hsub using fun n : ℕ ↦
    (isOmegaCover_iff.mp (mem_gammaCoversIn_iff.mp (hU n)).2.isOmegaCover).2 (Finset.range (n + 1))
  exact ⟨u, hu, mem_gammaCoversIn_iff.mpr ⟨Set.subset_univ _, isGammaCover_range_of_eventually_mem
    (fun n hn ↦ (isProperCover_iff.mp (isGammaCover_iff.mp (mem_gammaCoversIn_iff.mp (hU n)).2).1).2
      (hn ▸ hu n)) fun x ↦ Filter.eventually_atTop.mpr ⟨x, fun n hn ↦
        hsub n (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))⟩⟩⟩

/-- Positive witnesses on $\mathbb{N}$ for `HasFinSelection` and `HasUnionFinSelection`. -/
theorem hasFinSelection_and_hasUnionFinSelection_gammaCoversIn_univ_nat :
    HasFinSelection (gammaCoversIn (Set.univ : Set (Set ℕ)))
        (gammaCoversIn (Set.univ : Set (Set ℕ))) ∧
      HasUnionFinSelection (gammaCoversIn (Set.univ : Set (Set ℕ)))
        (gammaCoversIn (Set.univ : Set (Set ℕ))) :=
  ⟨hasSingleSelection_gammaCoversIn_univ_nat.hasFinSelection,
    hasSingleSelection_gammaCoversIn_univ_nat.hasUnionFinSelection⟩

/-- Negative witness on $\mathbb{N}$: neither $S_1$ nor $S_{\mathrm{fin}}$ holds from
$\mathcal{O}(\mathcal{P}(\mathbb{N}))$ to $\Gamma(\mathcal{P}(\mathbb{N}))$. -/
theorem not_hasFinSelection_properCoversIn_gammaCoversIn_univ_nat :
    ¬ HasFinSelection (properCoversIn (Set.univ : Set (Set ℕ)))
        (gammaCoversIn (Set.univ : Set (Set ℕ))) ∧
      ¬ HasSingleSelection (properCoversIn (Set.univ : Set (Set ℕ)))
        (gammaCoversIn (Set.univ : Set (Set ℕ))) := by
  have hfin : ¬ HasFinSelection (properCoversIn (Set.univ : Set (Set ℕ)))
      (gammaCoversIn (Set.univ : Set (Set ℕ))) := fun h ↦ by
    obtain ⟨V, hV, hgam⟩ := h (fun _ ↦ Set.range fun n : ℕ ↦ ({n} : Set ℕ)) fun _ ↦
      mem_properCoversIn_iff.mpr ⟨Set.subset_univ _, isProperCover_iff.mpr
        ⟨Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩,
          fun ⟨n, hn⟩ ↦ by
            dsimp only at hn; have : n + 1 ∈ ({n} : Set ℕ) := by rw [hn]; exact Set.mem_univ _
            simp at this⟩⟩
    have hG := isGammaCover_iff.mp (mem_gammaCoversIn_iff.mp hgam).2
    exact (hG.2.1.sdiff (Set.finite_singleton ({0} : Set ℕ))) ((hG.2.2 0).subset fun W ⟨hW, hne⟩ ↦
      ⟨hW, fun h0 ↦ hne (by
        rcases Set.mem_iUnion.mp hW with ⟨n, hn⟩; rcases (hV n).1 hn with ⟨k, rfl⟩
        simp [Set.mem_singleton_iff.mp h0])⟩)
  exact ⟨hfin, fun h1 ↦ hfin h1.hasFinSelection⟩

/-- Positive and negative witnesses on $\mathbb{R}^{\mathbb{N}}$ for `HasMinFinSelection`. -/
theorem exists_and_not_hasMinFinSelection_nat :
    (∃ ℱ 𝒢 : Set (Set (ℕ → ℝ)), ℱ.Nonempty ∧ HasMinFinSelection ℱ 𝒢) ∧
      (∃ ℱ 𝒢 : Set (Set (ℕ → ℝ)), ℱ.Nonempty ∧ 𝒢.Nonempty ∧ ¬ HasMinFinSelection ℱ 𝒢) := by
  refine ⟨⟨{F | (0 : ℕ → ℝ) ∈ F}, {G | (0 : ℕ → ℝ) ∈ G}, ⟨{(0 : ℕ → ℝ)}, rfl⟩, fun F hF ↦
      ⟨fun _ ↦ {(0 : ℕ → ℝ)}, fun n ↦ ⟨Set.singleton_subset_iff.mpr (hF n), Set.finite_singleton _⟩,
        ⟨0, finMinFun_singleton_eq _⟩⟩⟩,
    ⟨{{fun _ : ℕ ↦ (1 : ℝ)}}, {G | (0 : ℕ → ℝ) ∈ G}, ⟨_, rfl⟩, ⟨{(0 : ℕ → ℝ)}, rfl⟩, fun h ↦ ?_⟩⟩
  obtain ⟨H, hH, n, hn⟩ := h (fun _ ↦ {fun _ : ℕ ↦ (1 : ℝ)}) (fun _ ↦ rfl)
  have hval : finMinFun (H n) 0 = 1 := by
    by_cases hne : (H n).Nonempty
    · obtain ⟨f, hf⟩ := hne
      have heq : H n = {fun _ : ℕ ↦ (1 : ℝ)} := Set.Subset.antisymm (hH n).1
        (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp ((hH n).1 hf)) ▸ hf))
      simp [heq]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, finMinFun_empty]
  have h0 : finMinFun (H n) 0 = 0 := congrFun hn 0
  linarith
end Witnesses

end Topology
end
