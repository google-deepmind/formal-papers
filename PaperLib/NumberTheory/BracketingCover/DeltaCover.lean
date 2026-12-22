module

public import PaperLib.NumberTheory.BracketingCover.Basic
import PaperLib.NumberTheory.BracketingCover.Geometry

/-!
# $\delta$-Covers and Covering Numbers for Axis-Parallel Set Systems

Theory of finite $\delta$-covers $\Gamma \subseteq \mathcal{F}$ (with implicit empty set
$\emptyset \in \Gamma \cup \{\emptyset\}$), `ENat`-valued covering numbers
$N(\mathcal{F}, \delta) \in \mathbb{N}_\infty$, two-sided cardinality relations between covering
numbers and bracketing numbers $N_{[\,]}(\mathcal{F}, \delta)$, sharpness of the empty-set shift,
and the quadratic reduction from unanchored boxes $\mathcal{R}_d$ to anchored boxes $\mathcal{C}_d$
via coordinate reflection.

## Main declarations

* `setBracketWeight_eq_volume_real_sdiff`: equivalence between `setBracketWeight U V` and
  `volume.real (V \ U)` for measurable $U \subseteq V$ with finite upper measure.
* `IsSetDeltaCover`, `isSetDeltaCover_def`, `isSetDeltaCover_iff`, `IsSetDeltaCover.mono_delta`,
  `isSetDeltaCover_iff_volume_real_sdiff`: finite $\delta$-covers of set systems in $\mathbb{R}^d$.
* `setCoveringNumber`, `setCoveringNumber_def`, `setCoveringNumber_le_card`,
  `setCoveringNumber_ne_top_iff`, `exists_isSetDeltaCover_card_eq`,
  `setCoveringNumber_anti_delta`: `ℕ∞`-valued $\delta$-covering number and basic API.
* `exists_isSetDeltaCover_of_isSetBracketingCover`,
  `setCoveringNumber_le_two_mul_setBracketingNumber`,
  `exists_isSetBracketingCover_of_strict_deltaCover`,
  `exists_isSetBracketingCover_of_isSetDeltaCover_of_empty_mem`,
  `exists_isSetBracketingCover_of_isSetDeltaCover`,
  `two_mul_setBracketingNumber_le_setCoveringNumber_add_one_mul`: two-sided inequalities linking
  $\delta$-covers and $\delta$-bracketing covers.
* `exists_setCoveringNumber_two_mul_bracketing_gt`: concrete one-dimensional subfamily of
  $\mathcal{C}_1$ containing $\emptyset$ showing that the empty-set shift in the quadratic
  upper bound cannot be omitted.
* `exists_isSetDeltaCover_unanchoredBoxes_of_anchoredBoxes`,
  `setCoveringNumber_unanchoredBoxes_le_sq`,
  `setCoveringNumber_anchoredBoxes_le_unanchoredBoxes`,
  `setCoveringNumber_anchoredBoxes_ne_top_of_pos`,
  `setCoveringNumber_unanchoredBoxes_ne_top_of_pos`: quadratic unanchored-to-anchored reduction
  for $\delta$-covers (Gnewuch, 2008) and unconditional finiteness for $\delta > 0$.

## References

* Jasmin Fiedler, Michael Gnewuch, Christian Weiß, *New Bounds for the Extreme and the Star
  Discrepancy of Double-Infinite Matrices*, arXiv:2305.04686 (2023) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace NumberTheory.BracketingCover

private lemma sInf_deltaCoverCard_ne_top_iff {α : Type*} (P : Finset α → Prop) :
    sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ∃ Γ : Finset α, P Γ ∧ Γ.card = m} ≠ ⊤ ↔
      ∃ Γ : Finset α, P Γ := by
  refine ⟨fun hne ↦ ?_, fun ⟨Γ, hΓ⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top Γ.card) (sInf_le ⟨Γ.card, rfl, Γ, hΓ, rfl⟩)⟩
  by_contra! hall
  have hemp : {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ∃ Γ : Finset α, P Γ ∧ Γ.card = m} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, Γ, hΓ, _⟩ ↦ hall Γ hΓ
  exact hne (by rw [hemp, sInf_empty])

private lemma exists_deltaCoverCard_eq_sInf {α : Type*} {P : Finset α → Prop}
    (h : sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ∃ Γ : Finset α, P Γ ∧ Γ.card = m} ≠ ⊤) :
    ∃ Γ : Finset α, P Γ ∧ (Γ.card : ℕ∞) =
      sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ∃ Γ : Finset α, P Γ ∧ Γ.card = m} := by
  obtain ⟨Γ₀, hΓ₀⟩ := (sInf_deltaCoverCard_ne_top_iff P).mp h
  rcases csInf_mem
      (s := {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ∃ Γ : Finset α, P Γ ∧ Γ.card = m})
      ⟨Γ₀.card, Γ₀.card, rfl, Γ₀, hΓ₀, rfl⟩ with ⟨m, hm, Γ, hΓ, hcard⟩
  exact ⟨Γ, hΓ, by rw [hcard, ← hm]⟩

/-! ### 1. Set-System $\delta$-Covers and `ENat`-Valued Covering Numbers -/

section SetDeltaCovers

variable {d : ℕ}

/-- For measurable sets $U \subseteq V \subseteq \mathbb{R}^d$ with finite Lebesgue measure
$\lambda^d(V) < \infty$, the set-bracket weight $\lambda^d(V) - \lambda^d(U)$ equals
$\lambda^d(V \setminus U)$. -/
theorem setBracketWeight_eq_volume_real_sdiff {U V : Set (Fin d → ℝ)}
    (hUV : U ⊆ V) (hU : MeasurableSet U) (hV_fin : volume V ≠ ⊤) :
    setBracketWeight U V = volume.real (V \ U) := by
  have hU_fin : volume U ≠ ⊤ := ne_top_of_le_ne_top hV_fin (measure_mono hUV)
  rw [setBracketWeight_def, measureReal_def, measureReal_def, measureReal_def,
    measure_sdiff hUV hU.nullMeasurableSet hU_fin,
    ENNReal.toReal_sub_of_le (measure_mono hUV) hV_fin]

/-- Finite $\delta$-cover $\Gamma \subseteq \mathcal{F}$ of a set system
$\mathcal{F} \subseteq \mathcal{P}(\mathbb{R}^d)$: every $A \in \mathcal{F}$ is sandwiched
between $U, V \in \Gamma \cup \{\emptyset\}$ with $U \subseteq A \subseteq V$ and
$\lambda^d(V) - \lambda^d(U) \le \delta$. -/
def IsSetDeltaCover (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ)
    (Γ : Finset (Set (Fin d → ℝ))) : Prop :=
  (∀ A ∈ Γ, A ∈ 𝓕) ∧
    ∀ A ∈ 𝓕, ∃ U ∈ (Γ : Set (Set (Fin d → ℝ))) ∪ {∅},
      ∃ V ∈ (Γ : Set (Set (Fin d → ℝ))) ∪ {∅},
        U ⊆ A ∧ A ⊆ V ∧ setBracketWeight U V ≤ δ

theorem isSetDeltaCover_def (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ)
    (Γ : Finset (Set (Fin d → ℝ))) :
    IsSetDeltaCover 𝓕 δ Γ =
      ((∀ A ∈ Γ, A ∈ 𝓕) ∧
        ∀ A ∈ 𝓕, ∃ U ∈ (Γ : Set (Set (Fin d → ℝ))) ∪ {∅},
          ∃ V ∈ (Γ : Set (Set (Fin d → ℝ))) ∪ {∅},
            U ⊆ A ∧ A ⊆ V ∧ setBracketWeight U V ≤ δ) := by rfl

@[simp, grind =] theorem isSetDeltaCover_iff {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    {Γ : Finset (Set (Fin d → ℝ))} :
    IsSetDeltaCover 𝓕 δ Γ ↔
      (∀ A ∈ Γ, A ∈ 𝓕) ∧
        ∀ A ∈ 𝓕, ∃ U ∈ (Γ : Set (Set (Fin d → ℝ))) ∪ {∅},
          ∃ V ∈ (Γ : Set (Set (Fin d → ℝ))) ∪ {∅},
            U ⊆ A ∧ A ⊆ V ∧ setBracketWeight U V ≤ δ := by exact Iff.rfl

/-- Monotonicity of finite $\delta$-covers in the tolerance $\delta$. -/
theorem IsSetDeltaCover.mono_delta {𝓕 : Set (Set (Fin d → ℝ))} {δ₁ δ₂ : ℝ}
    {Γ : Finset (Set (Fin d → ℝ))} (hΓ : IsSetDeltaCover 𝓕 δ₁ Γ) (hδ : δ₁ ≤ δ₂) :
    IsSetDeltaCover 𝓕 δ₂ Γ := by
  rw [isSetDeltaCover_iff] at hΓ ⊢
  refine ⟨hΓ.1, fun A hA ↦ ?_⟩
  rcases hΓ.2 A hA with ⟨U, hU, V, hV, hUA, hAV, hW⟩
  exact ⟨U, hU, V, hV, hUA, hAV, hW.trans hδ⟩

/-- Equivalent characterization of `IsSetDeltaCover` using $\lambda^d(V \setminus U) \le \delta$
when every member of $\mathcal{F}$ is measurable with finite Lebesgue measure. -/
theorem isSetDeltaCover_iff_volume_real_sdiff {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    {Γ : Finset (Set (Fin d → ℝ))}
    (hmeas : ∀ A ∈ 𝓕, MeasurableSet A) (hfin : ∀ A ∈ 𝓕, volume A ≠ ⊤) :
    IsSetDeltaCover 𝓕 δ Γ ↔
      (∀ A ∈ Γ, A ∈ 𝓕) ∧
        ∀ A ∈ 𝓕, ∃ U ∈ (Γ : Set (Set (Fin d → ℝ))) ∪ {∅},
          ∃ V ∈ (Γ : Set (Set (Fin d → ℝ))) ∪ {∅},
            U ⊆ A ∧ A ⊆ V ∧ volume.real (V \ U) ≤ δ := by
  rw [isSetDeltaCover_iff]
  refine ⟨fun ⟨hsub, hcov⟩ ↦ ⟨hsub, fun A hA ↦ ?_⟩, fun ⟨hsub, hcov⟩ ↦ ⟨hsub, fun A hA ↦ ?_⟩⟩
  · rcases hcov A hA with ⟨U, hU, V, hV, hUA, hAV, hW⟩
    have hU_meas : MeasurableSet U := by
      rcases hU with hU | hU
      · exact hmeas U (hsub U hU)
      · rw [Set.mem_singleton_iff.mp hU]; exact MeasurableSet.empty
    have hV_fin : volume V ≠ ⊤ := by
      rcases hV with hV | hV
      · exact hfin V (hsub V hV)
      · rw [Set.mem_singleton_iff.mp hV, measure_empty]; exact ENNReal.zero_ne_top
    rw [setBracketWeight_eq_volume_real_sdiff (hUA.trans hAV) hU_meas hV_fin] at hW
    exact ⟨U, hU, V, hV, hUA, hAV, hW⟩
  · rcases hcov A hA with ⟨U, hU, V, hV, hUA, hAV, hW⟩
    have hU_meas : MeasurableSet U := by
      rcases hU with hU | hU
      · exact hmeas U (hsub U hU)
      · rw [Set.mem_singleton_iff.mp hU]; exact MeasurableSet.empty
    have hV_fin : volume V ≠ ⊤ := by
      rcases hV with hV | hV
      · exact hfin V (hsub V hV)
      · rw [Set.mem_singleton_iff.mp hV, measure_empty]; exact ENNReal.zero_ne_top
    rw [← setBracketWeight_eq_volume_real_sdiff (hUA.trans hAV) hU_meas hV_fin] at hW
    exact ⟨U, hU, V, hV, hUA, hAV, hW⟩

/-- The `ENat`-valued $\delta$-covering number $N(\mathcal{F}, \delta) \in \mathbb{N}_\infty$,
equal to $\top$ when no finite $\delta$-cover exists. -/
noncomputable def setCoveringNumber (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧
    ∃ Γ : Finset (Set (Fin d → ℝ)), IsSetDeltaCover 𝓕 δ Γ ∧ Γ.card = m}

theorem setCoveringNumber_def (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ) :
    setCoveringNumber 𝓕 δ = sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧
      ∃ Γ : Finset (Set (Fin d → ℝ)), IsSetDeltaCover 𝓕 δ Γ ∧ Γ.card = m} := by rfl

theorem setCoveringNumber_le_card {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    {Γ : Finset (Set (Fin d → ℝ))} (hΓ : IsSetDeltaCover 𝓕 δ Γ) :
    setCoveringNumber 𝓕 δ ≤ Γ.card := by
  rw [setCoveringNumber_def]
  exact sInf_le ⟨Γ.card, rfl, Γ, hΓ, rfl⟩

theorem setCoveringNumber_ne_top_iff {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ} :
    setCoveringNumber 𝓕 δ ≠ ⊤ ↔ ∃ Γ, IsSetDeltaCover 𝓕 δ Γ := by
  rw [setCoveringNumber_def]
  exact sInf_deltaCoverCard_ne_top_iff (IsSetDeltaCover 𝓕 δ)

theorem exists_isSetDeltaCover_card_eq {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    (h : setCoveringNumber 𝓕 δ ≠ ⊤) :
    ∃ Γ, IsSetDeltaCover 𝓕 δ Γ ∧ (Γ.card : ℕ∞) = setCoveringNumber 𝓕 δ := by
  rw [setCoveringNumber_def] at h ⊢
  exact exists_deltaCoverCard_eq_sInf h

theorem setCoveringNumber_anti_delta (𝓕 : Set (Set (Fin d → ℝ))) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : setCoveringNumber 𝓕 δ₂ ≤ setCoveringNumber 𝓕 δ₁ := by
  rw [setCoveringNumber_def 𝓕 δ₁]
  exact le_sInf fun _ ⟨_, hm, _, hΓ, hcard⟩ ↦
    hm ▸ hcard ▸ setCoveringNumber_le_card (hΓ.mono_delta hδ)

end SetDeltaCovers

/-! ### 2. Cardinality Relations Between Covering and Bracketing Numbers -/

section CoverVsBracket

variable {d : ℕ}

private lemma two_mul_card_filter_le_of_partialOrder {α : Type*} [PartialOrder α]
    [DecidableRel (α := α) (· ≤ ·)] (S : Finset α) :
    2 * ((S ×ˢ S).filter (fun p : α × α ↦ p.1 ≤ p.2)).card ≤ S.card * (S.card + 1) := by
  let P : Finset (α × α) := (S ×ˢ S).filter (fun p ↦ p.1 ≤ p.2)
  classical
  let Q : Finset (α × α) := (S ×ˢ S).filter (fun p ↦ p.2 ≤ p.1)
  have hQ_eq : Q = P.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hba⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, hba⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx⟩, hxy⟩
  have hcard_Q : Q.card = P.card := by
    rw [hQ_eq, Finset.card_image_of_injective P Prod.swap_injective]
  have hinter : P ∩ Q = S.image (fun x ↦ (x, x)) := by
    ext ⟨a, b⟩
    simp only [P, Q, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, hab⟩, ⟨_, hba⟩⟩
      exact ⟨a, ha, rfl, le_antisymm hab hba⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨⟨hx, hx⟩, le_rfl⟩⟩
  have hcard_inter : (P ∩ Q).card = S.card := by
    rw [hinter, Finset.card_image_of_injective S (fun _ _ h ↦ (Prod.mk.inj h).1)]
  have hunion : (P ∪ Q).card ≤ S.card * S.card := by
    have hsub : P ∪ Q ⊆ S ×ˢ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_product S S)
  have hsum := Finset.card_union_add_card_inter P Q
  rw [hcard_Q, hcard_inter] at hsum
  have hmul : S.card * S.card + S.card = S.card * (S.card + 1) := by ring
  change 2 * P.card ≤ S.card * (S.card + 1)
  omega

/-- Every finite $\delta$-bracketing cover $\mathcal{B}$ of $\mathcal{F}$ induces a finite
$\delta$-cover $\Gamma = \pi_1(\mathcal{B}) \cup \pi_2(\mathcal{B})$ of cardinality at most
$2 |\mathcal{B}|$. -/
theorem exists_isSetDeltaCover_of_isSetBracketingCover {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    {ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ))}
    (hℬ : IsSetBracketingCover 𝓕 δ ℬ) :
    ∃ Γ : Finset (Set (Fin d → ℝ)), IsSetDeltaCover 𝓕 δ Γ ∧ Γ.card ≤ 2 * ℬ.card := by
  classical
  let Γ : Finset (Set (Fin d → ℝ)) := ℬ.image Prod.fst ∪ ℬ.image Prod.snd
  refine ⟨Γ, isSetDeltaCover_iff.mpr ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_union.mp hA with h₁ | h₂
    · rcases Finset.mem_image.mp h₁ with ⟨p, hp, rfl⟩
      exact ((isSetBracketingCover_iff.mp hℬ).1 p hp).left_mem
    · rcases Finset.mem_image.mp h₂ with ⟨p, hp, rfl⟩
      exact ((isSetBracketingCover_iff.mp hℬ).1 p hp).right_mem
  · rcases (isSetBracketingCover_iff.mp hℬ).2 A hA with ⟨p, hp, hAp⟩
    have hp' := (isSetBracketingCover_iff.mp hℬ).1 p hp
    have hAp' := mem_setSystemBracket_iff.mp hAp
    refine ⟨p.1, Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem Prod.fst hp))),
      p.2, Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem Prod.snd hp))),
      hAp'.2.1, hAp'.2.2, hp'.weight_le⟩
  · calc Γ.card ≤ (ℬ.image Prod.fst).card + (ℬ.image Prod.snd).card := Finset.card_union_le _ _
      _ ≤ ℬ.card + ℬ.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * ℬ.card := by omega

/-- Linear upper bound $N(\mathcal{F}, \delta) \le 2 N_{[\,]}(\mathcal{F}, \delta)$ in
$\mathbb{N}_\infty$, unconditionally for all $\mathcal{F}$ and $\delta \in \mathbb{R}$. -/
theorem setCoveringNumber_le_two_mul_setBracketingNumber
    (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ) :
    setCoveringNumber 𝓕 δ ≤ 2 * setBracketingNumber 𝓕 δ := by
  by_cases htop : setBracketingNumber 𝓕 δ = ⊤
  · rw [htop, ENat.mul_top (by norm_num : (2 : ℕ∞) ≠ 0)]; exact le_top
  · obtain ⟨ℬ, hℬ, hcard⟩ := exists_isSetBracketingCover_card_eq htop
    obtain ⟨Γ, hΓ, hle⟩ := exists_isSetDeltaCover_of_isSetBracketingCover hℬ
    calc setCoveringNumber 𝓕 δ ≤ (Γ.card : ℕ∞) := setCoveringNumber_le_card hΓ
      _ ≤ ((2 * ℬ.card : ℕ) : ℕ∞) := Nat.cast_le.mpr hle
      _ = 2 * (ℬ.card : ℕ∞) := by push_cast; rfl
      _ = 2 * setBracketingNumber 𝓕 δ := by rw [hcard]

/-- Any strict finite $\delta$-cover $\Gamma \subseteq \mathcal{F}$ (requiring both enclosing
sets $U, V$ to lie directly in $\Gamma$) induces a finite $\delta$-bracketing cover $\mathcal{B}$
with $2 |\mathcal{B}| \le |\Gamma| (|\Gamma| + 1)$. -/
theorem exists_isSetBracketingCover_of_strict_deltaCover {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    {Γ : Finset (Set (Fin d → ℝ))}
    (hmem : ∀ A ∈ Γ, A ∈ 𝓕)
    (hcov : ∀ A ∈ 𝓕, ∃ U ∈ Γ, ∃ V ∈ Γ, U ⊆ A ∧ A ⊆ V ∧ setBracketWeight U V ≤ δ) :
    ∃ ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ)),
      IsSetBracketingCover 𝓕 δ ℬ ∧ 2 * ℬ.card ≤ Γ.card * (Γ.card + 1) := by
  classical
  let ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ)) :=
    (Γ ×ˢ Γ).filter (fun p ↦ p.1 ⊆ p.2 ∧ setBracketWeight p.1 p.2 ≤ δ)
  refine ⟨ℬ, isSetBracketingCover_iff.mpr ⟨fun p hp ↦ ?_, fun A hA ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_filter.mp hp with ⟨hpΓ, hsub, hW⟩
    rcases Finset.mem_product.mp hpΓ with ⟨h1, h2⟩
    exact isSetDeltaBracket_iff.mpr ⟨hmem p.1 h1, hmem p.2 h2, hsub, hW⟩
  · rcases hcov A hA with ⟨U, hU, V, hV, hUA, hAV, hW⟩
    exact ⟨(U, V), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hU, hV⟩, hUA.trans hAV, hW⟩,
      mem_setSystemBracket_iff.mpr ⟨hA, hUA, hAV⟩⟩
  · have hsub : ℬ ⊆ (Γ ×ˢ Γ).filter (fun p ↦ p.1 ≤ p.2) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpΓ, hUV, _⟩
      exact Finset.mem_filter.mpr ⟨hpΓ, hUV⟩
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans
      (two_mul_card_filter_le_of_partialOrder Γ)

/-- When $\emptyset \in \Gamma$, a finite $\delta$-cover $\Gamma$ of $\mathcal{F}$ induces a
finite $\delta$-bracketing cover $\mathcal{B}$ with $2 |\mathcal{B}| \le |\Gamma|(|\Gamma|+1)$. -/
theorem exists_isSetBracketingCover_of_isSetDeltaCover_of_empty_mem
    {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ} {Γ : Finset (Set (Fin d → ℝ))}
    (hEmpty : (∅ : Set (Fin d → ℝ)) ∈ Γ) (hΓ : IsSetDeltaCover 𝓕 δ Γ) :
    ∃ ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ)),
      IsSetBracketingCover 𝓕 δ ℬ ∧ 2 * ℬ.card ≤ Γ.card * (Γ.card + 1) := by
  have hΓ' := isSetDeltaCover_iff.mp hΓ
  refine exists_isSetBracketingCover_of_strict_deltaCover hΓ'.1 fun A hA ↦ ?_
  rcases hΓ'.2 A hA with ⟨U, hU, V, hV, hUA, hAV, hW⟩
  have hU' : U ∈ Γ := by
    rcases hU with hU | hU
    · exact Finset.mem_coe.mp hU
    · rw [Set.mem_singleton_iff.mp hU]; exact hEmpty
  have hV' : V ∈ Γ := by
    rcases hV with hV | hV
    · exact Finset.mem_coe.mp hV
    · rw [Set.mem_singleton_iff.mp hV]; exact hEmpty
  exact ⟨U, hU', V, hV', hUA, hAV, hW⟩

/-- When $\emptyset \in \mathcal{F}$, any finite $\delta$-cover $\Gamma$ of $\mathcal{F}$ induces
a finite $\delta$-bracketing cover $\mathcal{B}$ with
$2 |\mathcal{B}| \le (|\Gamma| + 1)(|\Gamma| + 2)$. -/
theorem exists_isSetBracketingCover_of_isSetDeltaCover {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    {Γ : Finset (Set (Fin d → ℝ))} (hEmpty : (∅ : Set (Fin d → ℝ)) ∈ 𝓕)
    (hΓ : IsSetDeltaCover 𝓕 δ Γ) :
    ∃ ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ)),
      IsSetBracketingCover 𝓕 δ ℬ ∧ 2 * ℬ.card ≤ (Γ.card + 1) * (Γ.card + 2) := by
  classical
  let S : Finset (Set (Fin d → ℝ)) := insert ∅ Γ
  have hΓ' := isSetDeltaCover_iff.mp hΓ
  have hS_mem : ∀ A ∈ S, A ∈ 𝓕 := fun A hA ↦ by
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact hEmpty
    · exact hΓ'.1 A hA
  have hS_cov : ∀ A ∈ 𝓕, ∃ U ∈ S, ∃ V ∈ S, U ⊆ A ∧ A ⊆ V ∧ setBracketWeight U V ≤ δ := by
    intro A hA
    rcases hΓ'.2 A hA with ⟨U, hU, V, hV, hUA, hAV, hW⟩
    have hU' : U ∈ S := by
      rcases hU with hU | hU
      · exact Finset.mem_insert_of_mem (Finset.mem_coe.mp hU)
      · rw [Set.mem_singleton_iff.mp hU]; exact Finset.mem_insert_self _ _
    have hV' : V ∈ S := by
      rcases hV with hV | hV
      · exact Finset.mem_insert_of_mem (Finset.mem_coe.mp hV)
      · rw [Set.mem_singleton_iff.mp hV]; exact Finset.mem_insert_self _ _
    exact ⟨U, hU', V, hV', hUA, hAV, hW⟩
  obtain ⟨ℬ, hℬ, hcard⟩ := exists_isSetBracketingCover_of_strict_deltaCover hS_mem hS_cov
  have hScard : S.card ≤ Γ.card + 1 := Finset.card_insert_le ∅ Γ
  exact ⟨ℬ, hℬ, hcard.trans (Nat.mul_le_mul hScard (Nat.add_le_add_right hScard 1))⟩

/-- Quadratic upper bound
$2 N_{[\,]}(\mathcal{F}, \delta) \le (N(\mathcal{F}, \delta) + 1)(N(\mathcal{F}, \delta) + 2)$
in $\mathbb{N}_\infty$ whenever $\emptyset \in \mathcal{F}$. -/
theorem two_mul_setBracketingNumber_le_setCoveringNumber_add_one_mul
    {𝓕 : Set (Set (Fin d → ℝ))} (hEmpty : (∅ : Set (Fin d → ℝ)) ∈ 𝓕) (δ : ℝ) :
    2 * setBracketingNumber 𝓕 δ ≤
      (setCoveringNumber 𝓕 δ + 1) * (setCoveringNumber 𝓕 δ + 2) := by
  by_cases htop : setCoveringNumber 𝓕 δ = ⊤
  · rw [htop, top_add, top_add, ENat.mul_top (by simp)]; exact le_top
  · obtain ⟨Γ, hΓ, hcard⟩ := exists_isSetDeltaCover_card_eq htop
    obtain ⟨ℬ, hℬ, hle⟩ := exists_isSetBracketingCover_of_isSetDeltaCover hEmpty hΓ
    calc 2 * setBracketingNumber 𝓕 δ
        ≤ 2 * (ℬ.card : ℕ∞) := mul_le_mul_right (setBracketingNumber_le_card hℬ) 2
      _ = ((2 * ℬ.card : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (((Γ.card + 1) * (Γ.card + 2) : ℕ) : ℕ∞) := Nat.cast_le.mpr hle
      _ = ((Γ.card : ℕ∞) + 1) * ((Γ.card : ℕ∞) + 2) := by push_cast; rfl
      _ = (setCoveringNumber 𝓕 δ + 1) * (setCoveringNumber 𝓕 δ + 2) := by rw [hcard]

/-- Sharpness of the empty-set shift in the quadratic relation between bracketing and covering
numbers: there exists $\mathcal{F} \subseteq \mathcal{C}_1$ containing $\emptyset$ with
$N(\mathcal{F}, 1/2) = 1$ and $N_{[\,]}(\mathcal{F}, 1/2) = 2$, so that
$N(\mathcal{F}, 1/2)(N(\mathcal{F}, 1/2) + 1) < 2 N_{[\,]}(\mathcal{F}, 1/2)$. -/
theorem exists_setCoveringNumber_two_mul_bracketing_gt :
    ∃ 𝓕 : Set (Set (Fin 1 → ℝ)),
      𝓕 ⊆ anchoredBoxes 1 ∧ (∅ : Set (Fin 1 → ℝ)) ∈ 𝓕 ∧
      setCoveringNumber 𝓕 (1 / 2 : ℝ) = 1 ∧
      setBracketingNumber 𝓕 (1 / 2 : ℝ) = 2 ∧
      setCoveringNumber 𝓕 (1 / 2 : ℝ) * (setCoveringNumber 𝓕 (1 / 2 : ℝ) + 1) <
        2 * setBracketingNumber 𝓕 (1 / 2 : ℝ) := by
  classical
  let A₀ : Set (Fin 1 → ℝ) := anchoredBox (1 : Fin 1 → ℝ)
  let 𝓕 : Set (Set (Fin 1 → ℝ)) := {∅, A₀}
  have h0_mem : (0 : Fin 1 → ℝ) ∈ A₀ :=
    mem_anchoredBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩
  have hA₀_ne : A₀ ≠ ∅ := Set.Nonempty.ne_empty ⟨0, h0_mem⟩
  have hnot_sub : ¬ (A₀ ⊆ ∅) := fun h ↦ h h0_mem
  have hvol_A₀ : volume.real A₀ = 1 := by
    have h01 : (0 : Fin 1 → ℝ) ≤ 1 := fun _ ↦ zero_le_one
    rw [show A₀ = anchoredBox (1 : Fin 1 → ℝ) from rfl, volume_real_anchoredBox h01,
      cornerVolume_one]
  have hW_empty_A₀ : setBracketWeight (∅ : Set (Fin 1 → ℝ)) A₀ = 1 := by
    rw [setBracketWeight_def, hvol_A₀, measureReal_empty, sub_zero]
  have hW_self : ∀ X : Set (Fin 1 → ℝ), setBracketWeight X X = 0 := fun X ↦ by
    rw [setBracketWeight_def, sub_self]
  have h𝓕_sub : 𝓕 ⊆ anchoredBoxes 1 := by
    intro A hA
    rcases hA with rfl | rfl
    · exact ⟨0, zero_mem_closedUnitCube 1, (anchoredBox_zero Nat.zero_lt_one).symm⟩
    · exact ⟨1, one_mem_closedUnitCube 1, rfl⟩
  have hcov_one : IsSetDeltaCover 𝓕 (1 / 2 : ℝ) {A₀} := by
    refine isSetDeltaCover_iff.mpr ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hA]; exact Or.inr rfl
    · rcases hA with rfl | rfl
      · exact ⟨∅, Or.inr rfl, ∅, Or.inr rfl, Set.Subset.rfl, Set.Subset.rfl,
          by rw [hW_self]; norm_num⟩
      · exact ⟨A₀, Or.inl (Finset.mem_coe.mpr (Finset.mem_singleton_self A₀)),
          A₀, Or.inl (Finset.mem_coe.mpr (Finset.mem_singleton_self A₀)),
          Set.Subset.rfl, Set.Subset.rfl, by rw [hW_self]; norm_num⟩
  have hN_eq : setCoveringNumber 𝓕 (1 / 2 : ℝ) = 1 := by
    refine le_antisymm ?_ ?_
    · exact (setCoveringNumber_le_card hcov_one).trans_eq (by simp)
    · rw [setCoveringNumber_def]
      refine le_sInf fun n ⟨m, hm, Γ, hΓ, hcard⟩ ↦ ?_
      have hne : Γ.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rcases (isSetDeltaCover_iff.mp hΓ).2 A₀ (Or.inr rfl) with ⟨_, _, V, hV, _, hAV, _⟩
        rw [hemp] at hV
        rcases hV with hV | hV
        · simp at hV
        · exact hnot_sub (Set.mem_singleton_iff.mp hV ▸ hAV)
      rw [hm, ← hcard]
      exact Nat.cast_le.mpr (Finset.one_le_card.mpr hne)
  have hbr_two : IsSetBracketingCover 𝓕 (1 / 2 : ℝ) {(∅, ∅), (A₀, A₀)} := by
    refine isSetBracketingCover_iff.mpr ⟨fun p hp ↦ ?_, fun A hA ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact isSetDeltaBracket_iff.mpr
          ⟨Or.inl rfl, Or.inl rfl, Set.Subset.rfl, by rw [hW_self]; norm_num⟩
      · exact isSetDeltaBracket_iff.mpr
          ⟨Or.inr rfl, Or.inr rfl, Set.Subset.rfl, by rw [hW_self]; norm_num⟩
    · rcases hA with rfl | rfl
      · exact ⟨(∅, ∅), by simp, mem_setSystemBracket_iff.mpr
          ⟨Or.inl rfl, Set.Subset.rfl, Set.Subset.rfl⟩⟩
      · exact ⟨(A₀, A₀), by simp, mem_setSystemBracket_iff.mpr
          ⟨Or.inr rfl, Set.Subset.rfl, Set.Subset.rfl⟩⟩
  have hB_eq : setBracketingNumber 𝓕 (1 / 2 : ℝ) = 2 := by
    refine le_antisymm ?_ ?_
    · have hpair_ne : ((∅ : Set (Fin 1 → ℝ)), (∅ : Set (Fin 1 → ℝ))) ≠ (A₀, A₀) :=
        fun h ↦ hA₀_ne (Prod.mk.inj h).1.symm
      exact (setBracketingNumber_le_card hbr_two).trans_eq (by simp [hpair_ne])
    · rw [setBracketingNumber_def]
      refine le_sInf fun n ⟨m, hm, ℬ, hℬ, hcard⟩ ↦ ?_
      have hℬ' := isSetBracketingCover_iff.mp hℬ
      have hmem1 : ((∅ : Set (Fin 1 → ℝ)), (∅ : Set (Fin 1 → ℝ))) ∈ ℬ := by
        rcases hℬ'.2 ∅ (Or.inl rfl) with ⟨p, hp, hmem⟩
        have hp' := hℬ'.1 p hp
        have hp1 : p.1 = ∅ := Set.subset_empty_iff.mp (mem_setSystemBracket_iff.mp hmem).2.1
        have hp2 : p.2 = ∅ := by
          rcases hp'.right_mem with h2 | h2
          · exact h2
          · exfalso
            have hw := hp'.weight_le
            rw [hp1, h2, hW_empty_A₀] at hw
            norm_num at hw
        have hp_eq : p = (∅, ∅) := Prod.ext hp1 hp2
        exact hp_eq ▸ hp
      have hmem2 : (A₀, A₀) ∈ ℬ := by
        rcases hℬ'.2 A₀ (Or.inr rfl) with ⟨p, hp, hmem⟩
        have hp' := hℬ'.1 p hp
        have hp2 : p.2 = A₀ := by
          rcases hp'.right_mem with h2 | h2
          · exfalso
            exact hnot_sub (h2 ▸ (mem_setSystemBracket_iff.mp hmem).2.2)
          · exact h2
        have hp1 : p.1 = A₀ := by
          rcases hp'.left_mem with h1 | h1
          · exfalso
            have hw := hp'.weight_le
            rw [h1, hp2, hW_empty_A₀] at hw
            norm_num at hw
          · exact h1
        have hp_eq : p = (A₀, A₀) := Prod.ext hp1 hp2
        exact hp_eq ▸ hp
      have hpair_ne : ((∅ : Set (Fin 1 → ℝ)), (∅ : Set (Fin 1 → ℝ))) ≠ (A₀, A₀) :=
        fun h ↦ hA₀_ne (Prod.mk.inj h).1.symm
      have hsub : ({((∅ : Set (Fin 1 → ℝ)), (∅ : Set (Fin 1 → ℝ))), (A₀, A₀)} : Finset _) ⊆ ℬ := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have h2 : 2 ≤ ℬ.card := by
        have hc := Finset.card_le_card hsub
        simpa [hpair_ne] using hc
      rw [hm, ← hcard]
      exact_mod_cast h2
  refine ⟨𝓕, h𝓕_sub, Or.inl rfl, hN_eq, hB_eq, ?_⟩
  rw [hN_eq, hB_eq]
  decide

end CoverVsBracket

/-! ### 3. Unanchored vs. Anchored Box $\delta$-Covers -/

section AnchoredUnanchoredDeltaCover

variable {d : ℕ}

private lemma one_sub_mem_closedUnitCube' {x : Fin d → ℝ} (hx : x ∈ closedUnitCube d) :
    1 - x ∈ closedUnitCube d :=
  mem_closedUnitCube_iff.mpr fun i ↦ by
    have hi := mem_closedUnitCube_iff.mp hx i
    simp only [Pi.sub_apply, Pi.one_apply]
    exact ⟨sub_nonneg.mpr hi.2, sub_le_self _ hi.1⟩

private noncomputable def chooseAnchoredCorner (A : Set (Fin d → ℝ)) : Fin d → ℝ := by
  classical
  exact if h : ∃ x ∈ closedUnitCube d, A = anchoredBox x ∧ A.Nonempty then Classical.choose h else 0

private lemma chooseAnchoredCorner_mem_closedUnitCube (A : Set (Fin d → ℝ)) :
    chooseAnchoredCorner A ∈ closedUnitCube d := by
  classical
  rw [chooseAnchoredCorner]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact zero_mem_closedUnitCube d

private lemma anchoredBox_chooseAnchoredCorner {A : Set (Fin d → ℝ)}
    (hA : A ∈ anchoredBoxes d) : anchoredBox (chooseAnchoredCorner A) = A := by
  classical
  rw [chooseAnchoredCorner]
  split_ifs with h
  · exact (Classical.choose_spec h).2.1.symm
  · rcases mem_anchoredBoxes_iff.mp hA with ⟨x, hx, rfl⟩
    have hemp : ¬ (anchoredBox x).Nonempty := fun hne ↦ h ⟨x, hx, rfl, hne⟩
    have hd : 0 < d := by
      by_contra h0
      obtain rfl : d = 0 := Nat.eq_zero_of_not_pos h0
      exact hemp ⟨0, mem_anchoredBox_iff.mpr fun i ↦ Fin.elim0 i⟩
    rw [anchoredBox_zero hd, Set.not_nonempty_iff_eq_empty.mp hemp]

private lemma volume_real_axisBox_one_sub_one {x : Fin d → ℝ} (hx : x ∈ closedUnitCube d) :
    volume.real (Discrepancy.axisBox (1 - x) 1) = cornerVolume x := by
  have hle : 1 - x ≤ (1 : Fin d → ℝ) := fun i ↦ by
    simp only [Pi.sub_apply, Pi.one_apply]
    exact sub_le_self 1 (mem_closedUnitCube_iff.mp hx i).1
  rw [volume_real_axisBox_eq_boxVolume, boxVolume_of_le hle, cornerVolume_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply, Pi.one_apply]
  ring

private lemma delta_nonneg_of_isSetDeltaCover_anchoredBoxes {δ : ℝ}
    {Γ : Finset (Set (Fin d → ℝ))} (hΓ : IsSetDeltaCover (anchoredBoxes d) δ Γ) : 0 ≤ δ := by
  have hΓ' := isSetDeltaCover_iff.mp hΓ
  rcases hΓ'.2 (anchoredBox (0 : Fin d → ℝ))
      (mem_anchoredBoxes_iff.mpr ⟨0, zero_mem_closedUnitCube d, rfl⟩) with
    ⟨U, _, V, hV, hU0, h0V, hW⟩
  have hV_fin : volume V ≠ ⊤ := by
    rcases hV with hV | hV
    · exact volume_ne_top_of_subset_closedUnitCube
        (subset_closedUnitCube_of_mem_anchoredBoxes (hΓ'.1 V (Finset.mem_coe.mp hV)))
    · rw [Set.mem_singleton_iff.mp hV, measure_empty]; exact ENNReal.zero_ne_top
  exact (setBracketWeight_nonneg (hU0.trans h0V) hV_fin).trans hW

/-- Given a finite $(\delta / 2)$-cover $\Gamma$ of anchored boxes $\mathcal{C}_d$, pairing
reflected lower corners $\mathbf{1} - x$ with upper corners $y$ produces a finite $\delta$-cover
$\Gamma'$ of unanchored boxes $\mathcal{R}_d$ of cardinality at most $|\Gamma|^2$. -/
theorem exists_isSetDeltaCover_unanchoredBoxes_of_anchoredBoxes {δ : ℝ}
    {Γ : Finset (Set (Fin d → ℝ))} (hΓ : IsSetDeltaCover (anchoredBoxes d) (δ / 2) Γ) :
    ∃ Γ' : Finset (Set (Fin d → ℝ)),
      IsSetDeltaCover (unanchoredBoxes d) δ Γ' ∧ Γ'.card ≤ Γ.card ^ 2 := by
  classical
  have hΓ' := isSetDeltaCover_iff.mp hΓ
  have hδ2 : 0 ≤ δ / 2 := delta_nonneg_of_isSetDeltaCover_anchoredBoxes hΓ
  have hδ : 0 ≤ δ := by linarith
  let φ : Set (Fin d → ℝ) × Set (Fin d → ℝ) → Set (Fin d → ℝ) :=
    fun p ↦ Discrepancy.axisBox (1 - chooseAnchoredCorner p.1) (chooseAnchoredCorner p.2)
  let Γ' : Finset (Set (Fin d → ℝ)) := (Γ ×ˢ Γ).image φ
  refine ⟨Γ', isSetDeltaCover_iff.mpr ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩,
    Finset.card_image_le.trans <| by rw [Finset.card_product, sq]⟩
  · rcases Finset.mem_image.mp hB with ⟨p, _, rfl⟩
    exact mem_unanchoredBoxes_iff.mpr
      ⟨1 - chooseAnchoredCorner p.1,
       one_sub_mem_closedUnitCube' (chooseAnchoredCorner_mem_closedUnitCube p.1),
       chooseAnchoredCorner p.2, chooseAnchoredCorner_mem_closedUnitCube p.2, rfl⟩
  · rcases mem_unanchoredBoxes_iff.mp hB with ⟨a, ha, b, hb, rfl⟩
    by_cases hBne : (Discrepancy.axisBox a b).Nonempty
    · have hab_lt : ∀ i, a i < b i := axisBox_nonempty_iff.mp hBne
      have hb_pos : ∀ i, 0 < b i := fun i ↦
        (mem_closedUnitCube_iff.mp ha i).1.trans_lt (hab_lt i)
      have ha1_pos : ∀ i, 0 < (1 - a) i := fun i ↦ by
        simp only [Pi.sub_apply, Pi.one_apply]
        linarith [hab_lt i, (mem_closedUnitCube_iff.mp hb i).2]
      have ha1_mem : 1 - a ∈ closedUnitCube d := one_sub_mem_closedUnitCube' ha
      rcases hΓ'.2 (anchoredBox b) (mem_anchoredBoxes_iff.mpr ⟨b, hb, rfl⟩) with
        ⟨Ub, hUb, Vb, hVb, hUb_sub, hb_Vb, hWb⟩
      rcases hΓ'.2 (anchoredBox (1 - a)) (mem_anchoredBoxes_iff.mpr ⟨1 - a, ha1_mem, rfl⟩) with
        ⟨Ua, hUa, Va, hVa, hUa_sub, ha_Va, hWa⟩
      have hVb_ne : Vb.Nonempty := (anchoredBox_nonempty_iff.mpr hb_pos).mono hb_Vb
      have hVa_ne : Va.Nonempty := (anchoredBox_nonempty_iff.mpr ha1_pos).mono ha_Va
      have hVb_mem : Vb ∈ Γ := by
        rcases hVb with hVb | hVb
        · exact Finset.mem_coe.mp hVb
        · exact absurd (Set.mem_singleton_iff.mp hVb) hVb_ne.ne_empty
      have hVa_mem : Va ∈ Γ := by
        rcases hVa with hVa | hVa
        · exact Finset.mem_coe.mp hVa
        · exact absurd (Set.mem_singleton_iff.mp hVa) hVa_ne.ne_empty
      let va := chooseAnchoredCorner Va
      let vb := chooseAnchoredCorner Vb
      have hva_cube : va ∈ closedUnitCube d := chooseAnchoredCorner_mem_closedUnitCube Va
      have hvb_cube : vb ∈ closedUnitCube d := chooseAnchoredCorner_mem_closedUnitCube Vb
      have hVa_eq : anchoredBox va = Va := anchoredBox_chooseAnchoredCorner (hΓ'.1 Va hVa_mem)
      have hVb_eq : anchoredBox vb = Vb := anchoredBox_chooseAnchoredCorner (hΓ'.1 Vb hVb_mem)
      have hb_le_vb : b ≤ vb :=
        (anchoredBox_subset_anchoredBox_iff hb_pos).mp (hVb_eq.symm ▸ hb_Vb)
      have ha1_le_va : 1 - a ≤ va :=
        (anchoredBox_subset_anchoredBox_iff ha1_pos).mp (hVa_eq.symm ▸ ha_Va)
      have h1va_le_a : 1 - va ≤ a := fun i ↦ by
        have hi := ha1_le_va i
        simp only [Pi.sub_apply, Pi.one_apply] at hi ⊢
        linarith
      let V : Set (Fin d → ℝ) := φ (Va, Vb)
      have hV_mem : V ∈ (Γ' : Set (Set (Fin d → ℝ))) ∪ {∅} :=
        Or.inl (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem φ (Finset.mem_product.mpr ⟨hVa_mem, hVb_mem⟩)))
      have hBV : Discrepancy.axisBox a b ⊆ V := axisBox_mono h1va_le_a hb_le_vb
      by_cases hUb_ne : Ub.Nonempty
      · by_cases hUa_ne : Ua.Nonempty
        · have hUb_mem : Ub ∈ Γ := by
            rcases hUb with hUb | hUb
            · exact Finset.mem_coe.mp hUb
            · exact absurd (Set.mem_singleton_iff.mp hUb) hUb_ne.ne_empty
          have hUa_mem : Ua ∈ Γ := by
            rcases hUa with hUa | hUa
            · exact Finset.mem_coe.mp hUa
            · exact absurd (Set.mem_singleton_iff.mp hUa) hUa_ne.ne_empty
          let ua := chooseAnchoredCorner Ua
          let ub := chooseAnchoredCorner Ub
          have hua_cube : ua ∈ closedUnitCube d := chooseAnchoredCorner_mem_closedUnitCube Ua
          have hub_cube : ub ∈ closedUnitCube d := chooseAnchoredCorner_mem_closedUnitCube Ub
          have hUa_eq : anchoredBox ua = Ua := anchoredBox_chooseAnchoredCorner (hΓ'.1 Ua hUa_mem)
          have hUb_eq : anchoredBox ub = Ub := anchoredBox_chooseAnchoredCorner (hΓ'.1 Ub hUb_mem)
          have hua_pos : ∀ i, 0 < ua i := anchoredBox_nonempty_iff.mp (hUa_eq.symm ▸ hUa_ne)
          have hub_pos : ∀ i, 0 < ub i := anchoredBox_nonempty_iff.mp (hUb_eq.symm ▸ hUb_ne)
          have hua_le_a1 : ua ≤ 1 - a :=
            (anchoredBox_subset_anchoredBox_iff hua_pos).mp (hUa_eq ▸ hUa_sub)
          have hub_le_b : ub ≤ b :=
            (anchoredBox_subset_anchoredBox_iff hub_pos).mp (hUb_eq ▸ hUb_sub)
          have ha_le_1ua : a ≤ 1 - ua := fun i ↦ by
            have hi := hua_le_a1 i
            simp only [Pi.sub_apply, Pi.one_apply] at hi ⊢
            linarith
          have h1va_le_1ua : 1 - va ≤ 1 - ua := h1va_le_a.trans ha_le_1ua
          have hub_le_vb : ub ≤ vb := hub_le_b.trans hb_le_vb
          let U : Set (Fin d → ℝ) := φ (Ua, Ub)
          refine ⟨U, Or.inl (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem φ (Finset.mem_product.mpr ⟨hUa_mem, hUb_mem⟩))),
            V, hV_mem, axisBox_mono ha_le_1ua hub_le_b, hBV, ?_⟩
          rw [setBracketWeight_def, volume_real_axisBox_eq_boxVolume,
            volume_real_axisBox_eq_boxVolume]
          have hsplit := boxVolume_sub_boxVolume_le_bracketWeight_add
            (one_sub_mem_closedUnitCube' hva_cube) (one_sub_mem_closedUnitCube' hua_cube)
            h1va_le_1ua hub_cube hvb_cube hub_le_vb
          rw [sub_sub_cancel 1 ua, sub_sub_cancel 1 va] at hsplit
          have hwa' : bracketWeight ua va ≤ δ / 2 := by
            rw [← setBracketWeight_anchoredBox (mem_closedUnitCube_iff_le.mp hua_cube).1
              (mem_closedUnitCube_iff_le.mp hva_cube).1, hUa_eq, hVa_eq]
            exact hWa
          have hwb' : bracketWeight ub vb ≤ δ / 2 := by
            rw [← setBracketWeight_anchoredBox (mem_closedUnitCube_iff_le.mp hub_cube).1
              (mem_closedUnitCube_iff_le.mp hvb_cube).1, hUb_eq, hVb_eq]
            exact hWb
          linarith
        · have hUa_emp : Ua = ∅ := Set.not_nonempty_iff_eq_empty.mp hUa_ne
          refine ⟨∅, Or.inr rfl, V, hV_mem, Set.empty_subset _, hBV, ?_⟩
          have hV_sub : V ⊆ Discrepancy.axisBox (1 - va) 1 :=
            axisBox_mono le_rfl (mem_closedUnitCube_iff_le.mp hvb_cube).2
          have hbox_fin : volume (Discrepancy.axisBox (1 - va) 1) ≠ ⊤ :=
            volume_ne_top_of_subset_closedUnitCube
              (subset_closedUnitCube_of_mem_unanchoredBoxes
                ⟨1 - va, one_sub_mem_closedUnitCube' hva_cube, 1, one_mem_closedUnitCube d, rfl⟩)
          have hvol_le : volume.real V ≤ volume.real Va := by
            calc volume.real V ≤ volume.real (Discrepancy.axisBox (1 - va) 1) :=
                  measureReal_mono hV_sub hbox_fin
              _ = cornerVolume va := volume_real_axisBox_one_sub_one hva_cube
              _ = volume.real (anchoredBox va) :=
                  (volume_real_anchoredBox (mem_closedUnitCube_iff_le.mp hva_cube).1).symm
              _ = volume.real Va := by rw [hVa_eq]
          rw [setBracketWeight_def, measureReal_empty, sub_zero]
          rw [hUa_emp, setBracketWeight_def, measureReal_empty, sub_zero] at hWa
          linarith
      · have hUb_emp : Ub = ∅ := Set.not_nonempty_iff_eq_empty.mp hUb_ne
        refine ⟨∅, Or.inr rfl, V, hV_mem, Set.empty_subset _, hBV, ?_⟩
        have hV_sub : V ⊆ Vb := by
          rw [← hVb_eq, anchoredBox_def]
          exact axisBox_mono (mem_closedUnitCube_iff_le.mp (one_sub_mem_closedUnitCube' hva_cube)).1
            le_rfl
        have hVb_fin : volume Vb ≠ ⊤ := volume_ne_top_of_subset_closedUnitCube
          (subset_closedUnitCube_of_mem_anchoredBoxes (hΓ'.1 Vb hVb_mem))
        have hvol_le : volume.real V ≤ volume.real Vb := measureReal_mono hV_sub hVb_fin
        rw [setBracketWeight_def, measureReal_empty, sub_zero]
        rw [hUb_emp, setBracketWeight_def, measureReal_empty, sub_zero] at hWb
        linarith
    · have hB_emp : Discrepancy.axisBox a b = ∅ := Set.not_nonempty_iff_eq_empty.mp hBne
      rw [hB_emp]
      exact ⟨∅, Or.inr rfl, ∅, Or.inr rfl, Set.Subset.rfl, Set.Subset.rfl,
        by rw [setBracketWeight_def, sub_self]; exact hδ⟩

/-- Quadratic upper bound $N(\mathcal{R}_d, \delta) \le N(\mathcal{C}_d, \delta / 2)^2$ in
$\mathbb{N}_\infty$, unconditionally for all $d \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem setCoveringNumber_unanchoredBoxes_le_sq (d : ℕ) (δ : ℝ) :
    setCoveringNumber (unanchoredBoxes d) δ ≤
      (setCoveringNumber (anchoredBoxes d) (δ / 2)) ^ 2 := by
  by_cases htop : setCoveringNumber (anchoredBoxes d) (δ / 2) = ⊤
  · rw [htop, sq]; exact le_top
  · obtain ⟨Γ, hΓ, hcard⟩ := exists_isSetDeltaCover_card_eq htop
    obtain ⟨Γ', hΓ', hle⟩ := exists_isSetDeltaCover_unanchoredBoxes_of_anchoredBoxes hΓ
    calc setCoveringNumber (unanchoredBoxes d) δ
        ≤ (Γ'.card : ℕ∞) := setCoveringNumber_le_card hΓ'
      _ ≤ ((Γ.card ^ 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr hle
      _ = (Γ.card : ℕ∞) ^ 2 := by push_cast; rfl
      _ = (setCoveringNumber (anchoredBoxes d) (δ / 2)) ^ 2 := by rw [hcard]

private lemma pos_of_not_nonempty_axisBox' {a a' : Fin d → ℝ}
    (hemp : ¬ (Discrepancy.axisBox a a').Nonempty) : 0 < d := by
  by_contra h0
  obtain rfl : d = 0 := Nat.eq_zero_of_not_pos h0
  exact hemp (axisBox_nonempty_iff.mpr fun i ↦ Fin.elim0 i)

private noncomputable def anchorBoxLeft (A : Set (Fin d → ℝ)) : Set (Fin d → ℝ) := by
  classical
  exact if h : ∃ a ∈ closedUnitCube d, ∃ a' ∈ closedUnitCube d,
      A = Discrepancy.axisBox a a' ∧ A.Nonempty
    then anchoredBox (Classical.choose (Classical.choose_spec h).2)
    else anchoredBox 0

private lemma anchorBoxLeft_mem (A : Set (Fin d → ℝ)) : anchorBoxLeft A ∈ anchoredBoxes d := by
  classical
  rw [anchorBoxLeft]
  split_ifs with h
  · exact mem_anchoredBoxes_iff.mpr ⟨_, (Classical.choose_spec (Classical.choose_spec h).2).1, rfl⟩
  · exact mem_anchoredBoxes_iff.mpr ⟨0, zero_mem_closedUnitCube d, rfl⟩

private lemma subset_anchorBoxLeft {A : Set (Fin d → ℝ)} (hA : A ∈ unanchoredBoxes d) :
    A ⊆ anchorBoxLeft A := by
  classical
  rw [anchorBoxLeft]
  split_ifs with h
  · rcases Classical.choose_spec (Classical.choose_spec h).2 with ⟨_, hA_eq, _⟩
    calc A = Discrepancy.axisBox (Classical.choose h) _ := hA_eq
      _ ⊆ anchoredBox _ := by
        rw [anchoredBox_def]
        exact axisBox_mono (mem_closedUnitCube_iff_le.mp (Classical.choose_spec h).1).1 le_rfl
  · rcases mem_unanchoredBoxes_iff.mp hA with ⟨a, ha, a', ha', rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp (fun hne ↦ h ⟨a, ha, a', ha', rfl, hne⟩)]
    exact Set.empty_subset _

private lemma anchorBoxLeft_subset_anchoredBox {A : Set (Fin d → ℝ)} {w : Fin d → ℝ}
    (hA : A ∈ unanchoredBoxes d) (hsub : A ⊆ anchoredBox w) :
    anchorBoxLeft A ⊆ anchoredBox w := by
  classical
  rw [anchorBoxLeft]
  split_ifs with h
  · rcases Classical.choose_spec (Classical.choose_spec h).2 with ⟨_, hA_eq, hne⟩
    exact anchoredBox_mono (le_of_axisBox_subset_anchoredBox (hA_eq ▸ hne) (hA_eq ▸ hsub))
  · rcases mem_unanchoredBoxes_iff.mp hA with ⟨a, ha, a', ha', rfl⟩
    rw [anchoredBox_zero (pos_of_not_nonempty_axisBox' fun hne ↦ h ⟨a, ha, a', ha', rfl, hne⟩)]
    exact Set.empty_subset _

private lemma anchorBoxLeft_anchoredBox {x : Fin d → ℝ} (hx : x ∈ closedUnitCube d) :
    anchorBoxLeft (anchoredBox x) = anchoredBox x := by
  refine Set.Subset.antisymm
    (anchorBoxLeft_subset_anchoredBox (anchoredBoxes_subset_unanchoredBoxes d ⟨x, hx, rfl⟩)
      Set.Subset.rfl)
    (subset_anchorBoxLeft (anchoredBoxes_subset_unanchoredBoxes d ⟨x, hx, rfl⟩))

/-- Lower bound $N(\mathcal{C}_d, \delta) \le N(\mathcal{R}_d, \delta)$ in $\mathbb{N}_\infty$,
unconditionally for all $d \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem setCoveringNumber_anchoredBoxes_le_unanchoredBoxes (d : ℕ) (δ : ℝ) :
    setCoveringNumber (anchoredBoxes d) δ ≤ setCoveringNumber (unanchoredBoxes d) δ := by
  classical
  rw [setCoveringNumber_def (unanchoredBoxes d) δ]
  refine le_sInf fun n ⟨m, hm, Γ, hΓ, hcard⟩ ↦ ?_
  have hΓ' := isSetDeltaCover_iff.mp hΓ
  have hδ : 0 ≤ δ := by
    rcases hΓ'.2 (anchoredBox (0 : Fin d → ℝ))
        (anchoredBoxes_subset_unanchoredBoxes d ⟨0, zero_mem_closedUnitCube d, rfl⟩) with
      ⟨U, _, V, hV, hU0, h0V, hW⟩
    have hV_fin : volume V ≠ ⊤ := by
      rcases hV with hV | hV
      · exact volume_ne_top_of_subset_closedUnitCube
          (subset_closedUnitCube_of_mem_unanchoredBoxes (hΓ'.1 V (Finset.mem_coe.mp hV)))
      · rw [Set.mem_singleton_iff.mp hV, measure_empty]; exact ENNReal.zero_ne_top
    exact (setBracketWeight_nonneg (hU0.trans h0V) hV_fin).trans hW
  let Γ' : Finset (Set (Fin d → ℝ)) := Γ.image anchorBoxLeft
  have hcov : IsSetDeltaCover (anchoredBoxes d) δ Γ' := by
    refine isSetDeltaCover_iff.mpr ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
    · rcases Finset.mem_image.mp hA with ⟨B, _, rfl⟩
      exact anchorBoxLeft_mem B
    · rcases mem_anchoredBoxes_iff.mp hA with ⟨w, hw, rfl⟩
      by_cases hne : (anchoredBox w).Nonempty
      · rcases hΓ'.2 (anchoredBox w) (anchoredBoxes_subset_unanchoredBoxes d hA) with
          ⟨U, hU, V, hV, hUw, hwV, hW⟩
        have hV_ne : V.Nonempty := hne.mono hwV
        have hV_mem : V ∈ Γ := by
          rcases hV with hV | hV
          · exact Finset.mem_coe.mp hV
          · exact absurd (Set.mem_singleton_iff.mp hV) hV_ne.ne_empty
        rcases mem_unanchoredBoxes_iff.mp (hΓ'.1 V hV_mem) with ⟨b, hb, b', hb', hV_eq⟩
        have hb0 : b = 0 := eq_zero_of_anchoredBox_subset_axisBox hne
          (mem_closedUnitCube_iff_le.mp hb).1 (hV_eq ▸ hwV)
        have hV_anc : V = anchoredBox b' := by rw [hV_eq, hb0, anchoredBox_def]
        have hV_in : V ∈ (Γ' : Set (Set (Fin d → ℝ))) ∪ {∅} := by
          refine Or.inl (Finset.mem_coe.mpr ?_)
          rw [hV_anc, ← anchorBoxLeft_anchoredBox hb', ← hV_anc]
          exact Finset.mem_image_of_mem anchorBoxLeft hV_mem
        rcases hU with hU | hU
        · have hU_mem : U ∈ Γ := Finset.mem_coe.mp hU
          have hU_un : U ∈ unanchoredBoxes d := hΓ'.1 U hU_mem
          refine ⟨anchorBoxLeft U,
            Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem anchorBoxLeft hU_mem)),
            V, hV_in, anchorBoxLeft_subset_anchoredBox hU_un hUw, hwV, ?_⟩
          have hvol_le : volume.real U ≤ volume.real (anchorBoxLeft U) :=
            measureReal_mono (subset_anchorBoxLeft hU_un)
              (volume_ne_top_of_subset_closedUnitCube
                (subset_closedUnitCube_of_mem_anchoredBoxes (anchorBoxLeft_mem U)))
          rw [setBracketWeight_def] at hW ⊢
          linarith
        · exact ⟨∅, Or.inr rfl, V, hV_in, Set.empty_subset _, hwV,
            Set.mem_singleton_iff.mp hU ▸ hW⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact ⟨∅, Or.inr rfl, ∅, Or.inr rfl, Set.Subset.rfl, Set.Subset.rfl,
          by rw [setBracketWeight_def, sub_self]; exact hδ⟩
  exact (setCoveringNumber_le_card hcov).trans
    (hm ▸ hcard ▸ Nat.cast_le.mpr Finset.card_image_le)

/-- For every $d \in \mathbb{N}$ and $\delta > 0$, the anchored-box covering number
$N(\mathcal{C}_d, \delta)$ is finite. -/
theorem setCoveringNumber_anchoredBoxes_ne_top_of_pos (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    setCoveringNumber (anchoredBoxes d) δ ≠ ⊤ :=
  ne_top_of_le_ne_top
    (WithTop.mul_ne_top (by norm_num : (2 : ℕ∞) ≠ ⊤)
      (setBracketingNumber_anchoredBoxes_ne_top_of_pos d hδ))
    (setCoveringNumber_le_two_mul_setBracketingNumber (anchoredBoxes d) δ)

/-- For every $d \in \mathbb{N}$ and $\delta > 0$, the unanchored-box covering number
$N(\mathcal{R}_d, \delta)$ is finite. -/
theorem setCoveringNumber_unanchoredBoxes_ne_top_of_pos (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    setCoveringNumber (unanchoredBoxes d) δ ≠ ⊤ :=
  ne_top_of_le_ne_top
    (WithTop.pow_ne_top (setCoveringNumber_anchoredBoxes_ne_top_of_pos d (half_pos hδ)))
    (setCoveringNumber_unanchoredBoxes_le_sq d δ)

end AnchoredUnanchoredDeltaCover

end NumberTheory.BracketingCover
