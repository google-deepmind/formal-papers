module

public import PaperLib.Topology.Spectral.CylindricSpace
public import PaperLib.Topology.Spectral.MonadicDuality

/-!
# Choice-Free Cylindric Proper-Filter Spectrum and Cylindric Stone Duality

This module constructs McDonald's $I$-dimensional spectral equivalence relations
`BoolProperFilter.cylFilterRel` ($E_i$) and diagonal subsets `BoolProperFilter.cylDiag`
($\Delta_{i,k} = \widehat{\delta_{i,k}}$) on `BoolProperFilter B` ($\mathrm{Spec}_{\mathrm{UV}}(B)$)
of a Henkin–Monk–Tarski cylindric Boolean algebra $B$, proves coordinate cylinder saturation
$E_i[\widehat{a}] = \widehat{\exists_i a}$ via `BoolProperFilter.cylWitnessFilter`, proves pairwise
commutation $E_i \circ E_k = E_k \circ E_i$ constructively without Zorn's lemma via the explicit
commutation witness filter `BoolProperFilter.cylCommWitnessFilter`, equips `BoolProperFilter B`
with `DiagFreeCylindricUVSpace` and `CylindricUVSpace` instances sharing `instUVSpace`
definitionally, upgrades `basicOpenOrderIso` to `basicOpenCylindricEquiv`, upgrades
`pointSpectrumHomeomorph` to `pointSpectrumIndexedRelHomeomorph` and
`pointSpectrumCylindricRelHomeomorph`, proves contravariant spectral functoriality, assembles
McDonald's choice-free categorical cylindric Stone duality
$(\mathbf{CBA}_I)^{\mathrm{op}} \simeq \mathbf{CUV}_I$ (`cylindricBoolAlgOpEquivCylindricUVSpace`),
and establishes four concrete non-discrete two-dimensional witnesses and axiom-independence models.

## Main declarations

- `BoolProperFilter.cylFilterRel`, `instIsEquivCylFilterRel`, `cylFilterRel_eq_monadicFilterRel`,
  `cylFilterRel_iff_forall_cylOp`, `cylWitnessFilter`, `self_mem_cylWitnessFilter`,
  `cylFilterRel_cylWitnessFilter`, `image_cylFilterRel_basicOpen`, `isMonadicUVRel_cylFilterRel`.
- `BoolProperFilter.cylCommWitnessFilter`, `cylFilterRel_left_cylCommWitnessFilter`,
  `cylFilterRel_cylCommWitnessFilter_right`, `cylFilterRel_comm`, `instDiagFreeCylindricUVSpace`.
- `BoolProperFilter.cylDiag`, `instCylindricUVSpace`, `basicOpenCylindricEquiv`,
  `pointSpectrumMap_cylRel_iff`, `pointSpectrumIndexedRelHomeomorph`,
  `pointSpectrumMap_mem_cylDiag_iff`, `pointSpectrumCylindricRelHomeomorph`.
- `BoolProperFilter.isCylindricUVMap_comap`, `spectrumCylindricUVMap`,
  `spectrumCylindricUVMap_id`, `spectrumCylindricUVMap_comp`,
  `cylindricBoolAlgOpToCylindricUVSpace`, `cylindricUVSpaceToCylindricBoolAlgOp`,
  `basicOpenCylindricBoolAlgIso`, `cylindricUVDualityUnitIso`, `cylindricUVDualityCounitIso`,
  `cylindricBoolAlgOpEquivCylindricUVSpace`.
- `SetRel.isMonadicQuantifier_image`, `negAllCylindricHom`, `negZeroLatticeHom`,
  `swapCoordLatticeHom`, `BoolProperFilter.nontrivial_nonDiscrete_cylindricUVSpace_fin2Bool`,
  `BoolProperFilter.exists_noncommuting_isMonadicUVRel_fin3`,
  `BoolProperFilter.univDiag_satisfies_trans_fails_offDiagDisjoint_fin2Bool`,
  `BoolProperFilter.isCylindricUVMap_comap_negAll_ne_id`,
  `BoolProperFilter.comap_negZero_comm_rel_not_preimage_diag`,
  `BoolProperFilter.comap_swapCoord_preimage_diag_not_comm_rel`.

## References

* Joseph McDonald, *Canonical completion and duality for cylindric ortholattices and cylindric
  Boolean algebras*, arXiv:2507.17715 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TopologicalSpace
open scoped SetRel

section CylindricProperFilterSpectrum
namespace BoolProperFilter
section DiagFreeSpectrum
variable {I B : Type*} [DiagFreeCylindricBooleanAlgebra I B]

/-- McDonald's $i$-th coordinate spectral equivalence relation $E_i$ on `BoolProperFilter B` for a
diagonal-free cylindric Boolean algebra $B$, defined by equality of direct `cylOp i`-images
$\{\exists_i x \mid x \in \alpha\} = \{\exists_i x \mid x \in \beta\}$. -/
def cylFilterRel (i : I) : SetRel (BoolProperFilter B) (BoolProperFilter B) :=
  {p | cylOp i '' (p.1 : Set B) = cylOp i '' (p.2 : Set B)}

lemma cylFilterRel_def (i : I) :
    cylFilterRel (I := I) (B := B) i =
      {p | cylOp i '' (p.1 : Set B) = cylOp i '' (p.2 : Set B)} := rfl

@[simp, grind =] lemma mem_cylFilterRel_iff {i : I} {α β : BoolProperFilter B} :
    α ~[cylFilterRel i] β ↔ cylOp i '' (α : Set B) = cylOp i '' (β : Set B) := Iff.rfl

/-- `BoolProperFilter.cylFilterRel i` agrees with `BoolProperFilter.monadicFilterRel` on the
$i$-th coordinate monadic reduct `DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i`. -/
lemma cylFilterRel_eq_monadicFilterRel (i : I) :
    cylFilterRel (I := I) (B := B) i =
      @monadicFilterRel B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) := by
  rw [cylFilterRel_def,
    @monadicFilterRel_def B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i)]
  rfl

/-- `BoolProperFilter.cylFilterRel i` is an equivalence relation (`SetRel.IsEquiv`) on
`BoolProperFilter B`. -/
instance instIsEquivCylFilterRel (i : I) : (cylFilterRel (I := I) (B := B) i).IsEquiv := by
  rw [cylFilterRel_eq_monadicFilterRel]
  exact @instIsEquivMonadicFilterRel B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i)

/-- Quantifier-closed membership characterization of `BoolProperFilter.cylFilterRel i`:
$\alpha \sim_{E_i} \beta$ iff $\exists_i a \in \alpha \leftrightarrow \exists_i a \in \beta$ for
every $a \in B$. -/
theorem cylFilterRel_iff_forall_cylOp {i : I} {α β : BoolProperFilter B} :
    α ~[cylFilterRel i] β ↔ ∀ a : B, cylOp i a ∈ α ↔ cylOp i a ∈ β := by
  rw [cylFilterRel_eq_monadicFilterRel]
  exact @monadicFilterRel_iff_forall_existsOp B
    (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) α β

/-- Constructive coordinate witness filter
$\alpha_{i,a,\beta} = \{z \in B \mid \exists b \in \beta,\; a \sqcap \exists_i b \le z\}$ in
`BoolProperFilter B` inverting relational saturation along `cylFilterRel i` whenever
$\exists_i a \in \beta$, reusing `monadicWitnessFilter` on the $i$-th coordinate reduct. -/
def cylWitnessFilter (i : I) (β : BoolProperFilter B) {a : B} (ha : cylOp i a ∈ β) :
    BoolProperFilter B :=
  @monadicWitnessFilter B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) β a ha

lemma cylWitnessFilter_def (i : I) (β : BoolProperFilter B) {a : B} (ha : cylOp i a ∈ β) :
    (cylWitnessFilter i β ha : Set B) = {z : B | ∃ b ∈ β, a ⊓ cylOp i b ≤ z} :=
  @monadicWitnessFilter_def B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) β a ha

@[grind =] lemma mem_cylWitnessFilter_iff {i : I} {β : BoolProperFilter B} {a z : B}
    {ha : cylOp i a ∈ β} : z ∈ cylWitnessFilter i β ha ↔ ∃ b ∈ β, a ⊓ cylOp i b ≤ z :=
  @mem_monadicWitnessFilter_iff B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) β a z ha

/-- For any proper filter $\beta$ on $B$ and $a \in B$ with $\exists_i a \in \beta$, the generating
element $a$ belongs to `BoolProperFilter.cylWitnessFilter i β ha`. -/
theorem self_mem_cylWitnessFilter (i : I) (β : BoolProperFilter B) {a : B}
    (ha : cylOp i a ∈ β) : a ∈ cylWitnessFilter i β ha :=
  @self_mem_monadicWitnessFilter B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) β a ha

/-- For any proper filter $\beta$ on $B$ and $a \in B$ with $\exists_i a \in \beta$,
`BoolProperFilter.cylWitnessFilter i β ha` is related to $\beta$ under `cylFilterRel i`. -/
theorem cylFilterRel_cylWitnessFilter (i : I) (β : BoolProperFilter B) {a : B}
    (ha : cylOp i a ∈ β) : cylWitnessFilter i β ha ~[cylFilterRel i] β := by
  rw [cylFilterRel_eq_monadicFilterRel]
  exact @monadicFilterRel_monadicWitnessFilter B
    (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) β a ha

/-- Constructive coordinate cylinder saturation on `BoolProperFilter B`:
$E_i[\widehat{a}] = \widehat{\exists_i a}$. -/
@[simp, grind =] theorem image_cylFilterRel_basicOpen (i : I) (a : B) :
    (cylFilterRel (I := I) (B := B) i).image (basicOpen a) = basicOpen (cylOp i a) := by
  rw [cylFilterRel_eq_monadicFilterRel]
  exact @image_monadicFilterRel_basicOpen B
    (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) a

/-- On `BoolProperFilter B`, each coordinate relation `cylFilterRel i` satisfies
`IsMonadicUVRel`. -/
theorem isMonadicUVRel_cylFilterRel (i : I) :
    IsMonadicUVRel (cylFilterRel (I := I) (B := B) i) := by
  rw [cylFilterRel_eq_monadicFilterRel]
  exact @isMonadicUVRel_monadicFilterRel B
    (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i)

private lemma cylOp_cylOp_mem_left {i k : I} {α β γ : BoolProperFilter B}
    (h₁ : α ~[cylFilterRel i] β) (h₂ : β ~[cylFilterRel k] γ) {c : B} (hc : c ∈ γ) :
    cylOp k (cylOp i c) ∈ α := by
  have hc₁ : cylOp k c ∈ γ := γ.mem_of_le (le_cylOp k c) hc
  have hc₂ : cylOp k c ∈ β := (cylFilterRel_iff_forall_cylOp.mp h₂ c).mpr hc₁
  have hc₃ : cylOp i (cylOp k c) ∈ β := β.mem_of_le (le_cylOp i (cylOp k c)) hc₂
  have hc₄ : cylOp i (cylOp k c) ∈ α := (cylFilterRel_iff_forall_cylOp.mp h₁ (cylOp k c)).mpr hc₃
  rwa [cylOp_comm] at hc₄

private lemma cylOp_cylOp_mem_right {i k : I} {α β γ : BoolProperFilter B}
    (h₁ : α ~[cylFilterRel i] β) (h₂ : β ~[cylFilterRel k] γ) {a : B} (ha : a ∈ α) :
    cylOp i (cylOp k a) ∈ γ := by
  have ha₁ : cylOp i a ∈ α := α.mem_of_le (le_cylOp i a) ha
  have ha₂ : cylOp i a ∈ β := (cylFilterRel_iff_forall_cylOp.mp h₁ a).mp ha₁
  have ha₃ : cylOp k (cylOp i a) ∈ β := β.mem_of_le (le_cylOp k (cylOp i a)) ha₂
  have ha₄ : cylOp k (cylOp i a) ∈ γ := (cylFilterRel_iff_forall_cylOp.mp h₂ (cylOp i a)).mp ha₃
  rwa [cylOp_comm] at ha₄

private lemma cylOp_left_le_of_inf_le {i k : I} {a c x : B}
    (h : cylOp k a ⊓ cylOp i c ≤ x) : cylOp k a ⊓ cylOp k (cylOp i c) ≤ cylOp k x := by
  have hmono := cylOp_mono k (inf_comm (cylOp k a) (cylOp i c) ▸ h)
  rw [cylOp_inf_cylOp, inf_comm] at hmono; exact hmono

private lemma cylOp_right_le_of_inf_le {i k : I} {a c x : B}
    (h : cylOp k a ⊓ cylOp i c ≤ x) : cylOp i (cylOp k a) ⊓ cylOp i c ≤ cylOp i x := by
  have hmono := cylOp_mono i h; rw [cylOp_inf_cylOp] at hmono; exact hmono

/-- Constructive (choice-free) commutation witness filter
$\delta_{\alpha,\beta,\gamma} = \{z \in B \mid \exists a \in \alpha,\; \exists c \in \gamma,\;
\exists_k a \sqcap \exists_i c \le z\}$ in `BoolProperFilter B` proving
$E_i \circ E_k = E_k \circ E_i$ without Zorn's lemma whenever $(\alpha, \beta) \in E_i$ and
$(\beta, \gamma) \in E_k$. -/
def cylCommWitnessFilter {i k : I} {α β γ : BoolProperFilter B}
    (h₁ : α ~[cylFilterRel i] β) (h₂ : β ~[cylFilterRel k] γ) : BoolProperFilter B :=
  mk ((Order.IsPFilter.of_def
    (F := {z : B | ∃ a ∈ α, ∃ c ∈ γ, cylOp k a ⊓ cylOp i c ≤ z})
    ⟨⊤, ⊤, α.top_mem, ⊤, γ.top_mem, le_top⟩
    (fun z₁ ⟨a₁, ha₁, c₁, hc₁, hz₁⟩ z₂ ⟨a₂, ha₂, c₂, hc₂, hz₂⟩ ↦
      ⟨z₁ ⊓ z₂, ⟨a₁ ⊓ a₂, α.inf_mem ha₁ ha₂, c₁ ⊓ c₂, γ.inf_mem hc₁ hc₂,
        le_inf
          ((inf_le_inf (cylOp_mono k inf_le_left) (cylOp_mono i inf_le_left)).trans hz₁)
          ((inf_le_inf (cylOp_mono k inf_le_right) (cylOp_mono i inf_le_right)).trans hz₂)⟩,
        inf_le_left, inf_le_right⟩)
    (fun h₁₂ ⟨a, ha, c, hc, hz⟩ ↦ ⟨a, ha, c, hc, hz.trans h₁₂⟩)).toPFilter)
    (Order.PFilter.isProper_of_notMem (x := ⊥) fun ⟨a, ha, c, hc, hbot⟩ ↦ by
      have hbot' : cylOp k a ⊓ cylOp i c ≤ ⊥ := hbot
      have h' : cylOp i c ⊓ cylOp k a ≤ ⊥ := inf_comm (cylOp k a) (cylOp i c) ▸ hbot'
      have hle : cylOp k a ⊓ cylOp k (cylOp i c) ≤ ⊥ := by
        simpa only [cylOp_inf_cylOp, inf_comm, cylOp_bot] using cylOp_mono k h'
      have hc₁ : cylOp k c ∈ γ := γ.mem_of_le (le_cylOp k c) hc
      have hc₂ : cylOp k c ∈ β := (cylFilterRel_iff_forall_cylOp.mp h₂ c).mpr hc₁
      have hc₃ : cylOp i (cylOp k c) ∈ β := β.mem_of_le (le_cylOp i (cylOp k c)) hc₂
      have hc₄ : cylOp k (cylOp i c) ∈ α := by
        rw [cylOp_comm]; exact (cylFilterRel_iff_forall_cylOp.mp h₁ (cylOp k c)).mpr hc₃
      exact α.bot_notMem (α.mem_of_le hle (α.inf_mem (α.mem_of_le (le_cylOp k a) ha) hc₄)))

lemma cylCommWitnessFilter_def {i k : I} {α β γ : BoolProperFilter B}
    (h₁ : α ~[cylFilterRel i] β) (h₂ : β ~[cylFilterRel k] γ) :
    (cylCommWitnessFilter h₁ h₂ : Set B) =
      {z : B | ∃ a ∈ α, ∃ c ∈ γ, cylOp k a ⊓ cylOp i c ≤ z} := rfl

@[grind =] lemma mem_cylCommWitnessFilter_iff {i k : I} {α β γ : BoolProperFilter B}
    {h₁ : α ~[cylFilterRel i] β} {h₂ : β ~[cylFilterRel k] γ} {z : B} :
    z ∈ cylCommWitnessFilter h₁ h₂ ↔
      ∃ a ∈ α, ∃ c ∈ γ, cylOp k a ⊓ cylOp i c ≤ z := Iff.rfl

/-- Left relation leg of the commutation witness filter: $\alpha \sim_{E_k}
\delta_{\alpha,\beta,\gamma}$. -/
theorem cylFilterRel_left_cylCommWitnessFilter {i k : I} {α β γ : BoolProperFilter B}
    (h₁ : α ~[cylFilterRel i] β) (h₂ : β ~[cylFilterRel k] γ) :
    α ~[cylFilterRel k] cylCommWitnessFilter h₁ h₂ := by
  refine cylFilterRel_iff_forall_cylOp.mpr fun x ↦ ?_
  rw [mem_cylCommWitnessFilter_iff]
  refine ⟨fun hx ↦ ⟨cylOp k x, hx, ⊤, γ.top_mem, by rw [cylOp_idem]; exact inf_le_left⟩,
    fun ⟨a, ha, c, hc, hle⟩ ↦ ?_⟩
  have hstep : cylOp k a ⊓ cylOp k (cylOp i c) ≤ cylOp k x := by
    simpa only [cylOp_idem] using cylOp_left_le_of_inf_le hle
  exact α.mem_of_le hstep
    (α.inf_mem (α.mem_of_le (le_cylOp k a) ha) (cylOp_cylOp_mem_left h₁ h₂ hc))

/-- Right relation leg of the commutation witness filter: $\delta_{\alpha,\beta,\gamma}
\sim_{E_i} \gamma$. -/
theorem cylFilterRel_cylCommWitnessFilter_right {i k : I} {α β γ : BoolProperFilter B}
    (h₁ : α ~[cylFilterRel i] β) (h₂ : β ~[cylFilterRel k] γ) :
    cylCommWitnessFilter h₁ h₂ ~[cylFilterRel i] γ := by
  refine cylFilterRel_iff_forall_cylOp.mpr fun x ↦ ?_
  rw [mem_cylCommWitnessFilter_iff]
  refine ⟨fun ⟨a, ha, c, hc, hle⟩ ↦ ?_,
    fun hx ↦ ⟨⊤, α.top_mem, cylOp i x, hx, by rw [cylOp_idem]; exact inf_le_right⟩⟩
  have hstep : cylOp i (cylOp k a) ⊓ cylOp i c ≤ cylOp i x := by
    simpa only [cylOp_idem] using cylOp_right_le_of_inf_le hle
  exact γ.mem_of_le hstep
    (γ.inf_mem (cylOp_cylOp_mem_right h₁ h₂ ha) (γ.mem_of_le (le_cylOp i c) hc))

/-- Zorn-free pairwise commutation of the spectral equivalence relations:
`cylFilterRel i ○ cylFilterRel k = cylFilterRel k ○ cylFilterRel i`. -/
theorem cylFilterRel_comm (i k : I) :
    cylFilterRel (I := I) (B := B) i ○ cylFilterRel k =
      cylFilterRel k ○ cylFilterRel i := by
  suffices hsub : ∀ i' k' : I,
      cylFilterRel (I := I) (B := B) i' ○ cylFilterRel k' ⊆
        cylFilterRel k' ○ cylFilterRel i' from
    Set.Subset.antisymm (hsub i k) (hsub k i)
  rintro i' k' ⟨α, γ⟩ ⟨β, h₁, h₂⟩
  exact ⟨cylCommWitnessFilter h₁ h₂, cylFilterRel_left_cylCommWitnessFilter h₁ h₂,
    cylFilterRel_cylCommWitnessFilter_right h₁ h₂⟩

/-- For every diagonal-free cylindric Boolean algebra $B$, `BoolProperFilter B` is a diagonal-free
cylindric upper Vietoris space (`DiagFreeCylindricUVSpace`) with coordinate relations
`BoolProperFilter.cylFilterRel`, extending `BoolProperFilter.instUVSpace` definitionally. -/
instance instDiagFreeCylindricUVSpace : DiagFreeCylindricUVSpace I (BoolProperFilter B) where
  rel := cylFilterRel
  isMonadicUVRel := isMonadicUVRel_cylFilterRel
  rel_comm := cylFilterRel_comm

lemma diagFreeCylindricUVSpace_rel_eq (i : I) :
    (DiagFreeCylindricUVSpace.rel (I := I) (X := BoolProperFilter B) i) = cylFilterRel i := rfl

end DiagFreeSpectrum

section CylindricSpectrum

variable {I B : Type*} [CylindricBooleanAlgebra I B]

/-- The spectral diagonal subset $\Delta_{i,k} := \widehat{\delta_{i,k}}$ on
`BoolProperFilter B`. -/
def cylDiag (i k : I) : Set (BoolProperFilter B) := basicOpen (diag i k)

lemma cylDiag_def (i k : I) : cylDiag (I := I) (B := B) i k = basicOpen (diag i k) := rfl

@[simp, grind =] lemma mem_cylDiag_iff {i k : I} {F : BoolProperFilter B} :
    F ∈ cylDiag (I := I) i k ↔ diag i k ∈ F := Iff.rfl

/-- For every cylindric Boolean algebra $B$, `BoolProperFilter B` is a cylindric upper Vietoris
space (`CylindricUVSpace`) with diagonal subsets `BoolProperFilter.cylDiag`, extending
`BoolProperFilter.instDiagFreeCylindricUVSpace` definitionally. -/
instance instCylindricUVSpace : CylindricUVSpace I (BoolProperFilter B) where
  __ := instDiagFreeCylindricUVSpace (I := I) (B := B)
  diag := cylDiag
  isCoReg_diag i k := isCoReg_basicOpen (diag i k)
  diag_symm i k := by rw [cylDiag_def, cylDiag_def, diag_symm]
  diag_self i := by rw [cylDiag_def, diag_self, basicOpen_top]
  image_diag_inter_diag {i k l} hik hlk := by
    rw [diagFreeCylindricUVSpace_rel_eq, cylDiag_def, cylDiag_def, cylDiag_def,
      ← basicOpen_inf, image_cylFilterRel_basicOpen, cylOp_diag_inf_diag hik hlk]
  disjoint_image_diag_inter_specCompl {i k} hik U := by
    obtain ⟨b, hb⟩ := exists_basicOpen_eq_of_isCoReg U.isCoReg
    rw [diagFreeCylindricUVSpace_rel_eq, cylDiag_def, ← hb, specCompl_basicOpen,
      ← basicOpen_inf, ← basicOpen_inf, image_cylFilterRel_basicOpen,
      image_cylFilterRel_basicOpen, ← basicOpen_inf,
      cylOp_diag_inf_inf_cylOp_diag_inf_compl hik b, basicOpen_bot]

lemma cylindricUVSpace_diag_eq (i k : I) :
    (CylindricUVSpace.diag (I := I) (X := BoolProperFilter B) i k) = cylDiag i k := rfl

/-- Canonical cylindric Boolean algebra isomorphism
$B \simeq \mathcal{COREG}(\mathrm{Spec}_{\mathrm{CUV}}(B))$ upgrading
`BoolProperFilter.basicOpenOrderIso`. -/
noncomputable def basicOpenCylindricEquiv :
    CylindricBooleanEquiv I B (CoReg (BoolProperFilter B)) where
  toRelIso := basicOpenOrderIso
  map_cylOp' i b := SetLike.ext' <| by
    change ((basicOpenOrderIso (B := B) (cylOp i b) : CoReg (BoolProperFilter B)) :
        Set (BoolProperFilter B)) =
      ((cylOp i (basicOpenOrderIso (B := B) b) : CoReg (BoolProperFilter B)) :
        Set (BoolProperFilter B))
    rw [coe_basicOpenOrderIso_apply, CoReg.coe_cylOp, coe_basicOpenOrderIso_apply,
      diagFreeCylindricUVSpace_rel_eq, image_cylFilterRel_basicOpen]
  map_diag' i k := SetLike.ext' <| by
    change ((basicOpenOrderIso (B := B) (diag i k) : CoReg (BoolProperFilter B)) :
        Set (BoolProperFilter B)) =
      ((CylindricBooleanAlgebra.diag (B := CoReg (BoolProperFilter B)) i k :
        CoReg (BoolProperFilter B)) : Set (BoolProperFilter B))
    rw [coe_basicOpenOrderIso_apply, CoReg.coe_diag, cylindricUVSpace_diag_eq, cylDiag_def]

lemma basicOpenCylindricEquiv_apply (b : B) :
    basicOpenCylindricEquiv (I := I) b = basicOpenOrderIso b := rfl

@[simp, grind =] lemma coe_basicOpenCylindricEquiv_apply (b : B) :
    (basicOpenCylindricEquiv (I := I) b : Set (BoolProperFilter B)) = basicOpen b :=
  coe_basicOpenOrderIso_apply b

@[simp, grind =] lemma mem_basicOpenCylindricEquiv_iff {b : B} {F : BoolProperFilter B} :
    F ∈ basicOpenCylindricEquiv (I := I) b ↔ b ∈ F := mem_basicOpenOrderIso_iff

@[simp, grind =] lemma basicOpenCylindricEquiv_symm_apply (U : CoReg (BoolProperFilter B)) :
    (basicOpenCylindricEquiv (I := I)).symm U = basicOpenOrderIso.symm U := rfl

end CylindricSpectrum

section Comap

variable {I A B C : Type*} [CylindricBooleanAlgebra I A] [CylindricBooleanAlgebra I B]
  [CylindricBooleanAlgebra I C]

/-- Contravariant proper-filter preimage along a `CylindricBooleanHom` $h : A \to B$ satisfies
`IsCylindricUVMap`. -/
theorem isCylindricUVMap_comap (h : CylindricBooleanHom I A B) :
    IsCylindricUVMap I (comap h.toBoundedLatticeHom) := by
  refine (isCylindricUVMap_iff I).mpr ⟨isUVMap_comap h.toBoundedLatticeHom, fun i U ↦ ?_,
    fun i k ↦ ?_⟩
  · obtain ⟨a, ha⟩ := exists_basicOpen_eq_of_isCoReg U.isCoReg
    rw [← ha, diagFreeCylindricUVSpace_rel_eq, diagFreeCylindricUVSpace_rel_eq,
      preimage_comap_basicOpen, image_cylFilterRel_basicOpen,
      image_cylFilterRel_basicOpen, preimage_comap_basicOpen,
      CylindricBooleanHom.toBoundedLatticeHom_apply,
      CylindricBooleanHom.toBoundedLatticeHom_apply, map_cylOp]
  · rw [cylindricUVSpace_diag_eq, cylindricUVSpace_diag_eq, cylDiag_def, cylDiag_def,
      preimage_comap_basicOpen, CylindricBooleanHom.toBoundedLatticeHom_apply, map_diag]

/-- Bundled cylindric upper Vietoris map $\mathrm{Spec}_{\mathrm{CUV}}(h)$ induced contravariantly
by a cylindric Boolean algebra homomorphism $h : A \to B$. -/
def spectrumCylindricUVMap (h : CylindricBooleanHom I A B) :
    CylindricUVMap I (BoolProperFilter B) (BoolProperFilter A) :=
  CylindricUVMap.mk (comap h.toBoundedLatticeHom) (isCylindricUVMap_comap h)

lemma spectrumCylindricUVMap_def (h : CylindricBooleanHom I A B) :
    spectrumCylindricUVMap h =
      CylindricUVMap.mk (comap h.toBoundedLatticeHom) (isCylindricUVMap_comap h) := rfl

@[simp, grind =] lemma spectrumCylindricUVMap_apply (h : CylindricBooleanHom I A B)
    (F : BoolProperFilter B) : spectrumCylindricUVMap h F = comap h.toBoundedLatticeHom F :=
  CylindricUVMap.mk_apply (comap h.toBoundedLatticeHom) (isCylindricUVMap_comap h) F

/-- `BoolProperFilter.spectrumCylindricUVMap` sends `CylindricBooleanHom.id` to
`CylindricUVMap.id`. -/
@[simp] theorem spectrumCylindricUVMap_id :
    spectrumCylindricUVMap (CylindricBooleanHom.id I B) =
      CylindricUVMap.id I (BoolProperFilter B) :=
  CylindricUVMap.ext fun F ↦ by
    rw [spectrumCylindricUVMap_apply, CylindricUVMap.id_apply]
    exact ext fun a ↦ by
      simp only [mem_comap_iff, CylindricBooleanHom.toBoundedLatticeHom_apply,
        CylindricBooleanHom.id_apply]

/-- `BoolProperFilter.spectrumCylindricUVMap` reverses composition of cylindric Boolean
homomorphisms. -/
@[simp] theorem spectrumCylindricUVMap_comp (g : CylindricBooleanHom I B C)
    (f : CylindricBooleanHom I A B) :
    spectrumCylindricUVMap (g.comp f) =
      (spectrumCylindricUVMap f).comp (spectrumCylindricUVMap g) :=
  CylindricUVMap.ext fun F ↦ by
    rw [spectrumCylindricUVMap_apply, CylindricUVMap.comp_apply, spectrumCylindricUVMap_apply,
      spectrumCylindricUVMap_apply]
    exact ext fun a ↦ by
      simp only [mem_comap_iff, CylindricBooleanHom.toBoundedLatticeHom_apply,
        CylindricBooleanHom.comp_apply]

end Comap
end BoolProperFilter

section PointSpectrum
section DiagFreePointSpectrum
variable {I X : Type*} [TopologicalSpace X] [DiagFreeCylindricUVSpace I X]

/-- On any diagonal-free cylindric upper Vietoris space $X$, `pointSpectrumMap X` preserves and
reflects each coordinate relation `DiagFreeCylindricUVSpace.rel i`. -/
theorem pointSpectrumMap_cylRel_iff {i : I} {x y : X} :
    pointSpectrumMap X x ~[BoolProperFilter.cylFilterRel (I := I) i] pointSpectrumMap X y ↔
      x ~[DiagFreeCylindricUVSpace.rel (I := I) i] y := by
  let _ : MonadicUVSpace X := DiagFreeCylindricUVSpace.monadicUVSpace i
  rw [BoolProperFilter.cylFilterRel_iff_forall_cylOp]
  change (∀ a : CoReg X, cylOp (I := I) i a ∈ pointSpectrumMap X x ↔
      cylOp (I := I) i a ∈ pointSpectrumMap X y) ↔ x ~[MonadicUVSpace.rel] y
  rw [MonadicUVSpace.rel_iff_forall_existsOp_mem]
  simp only [mem_pointSpectrumMap_iff]
  refine forall_congr' fun U ↦ ?_
  have hmem : ∀ z : X, z ∈ cylOp (I := I) i U ↔ z ∈ existsOp U := fun z ↦ by
    rw [CoReg.mem_cylOp_iff, CoReg.mem_existsOp_iff]; rfl
  rw [hmem x, hmem y]

variable (I X) in
/-- Every diagonal-free cylindric upper Vietoris space $X$ is canonically indexed-relationally
homeomorphic (`IndexedRelHomeomorph`) to `BoolProperFilter (CoReg X)` via
$x \mapsto \mathcal{COREG}_X(x)$. -/
noncomputable def pointSpectrumIndexedRelHomeomorph :
    IndexedRelHomeomorph I X (BoolProperFilter (CoReg X)) where
  toHomeomorph := pointSpectrumHomeomorph X
  map_rel_iff' {i x₁ x₂} := by
    change pointSpectrumHomeomorph X x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i]
        pointSpectrumHomeomorph X x₂ ↔ x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] x₂
    rw [pointSpectrumHomeomorph_apply, pointSpectrumHomeomorph_apply,
      BoolProperFilter.diagFreeCylindricUVSpace_rel_eq, pointSpectrumMap_cylRel_iff]

lemma toHomeomorph_pointSpectrumIndexedRelHomeomorph :
    (pointSpectrumIndexedRelHomeomorph I X).toHomeomorph = pointSpectrumHomeomorph X := rfl

@[simp, grind =] lemma pointSpectrumIndexedRelHomeomorph_apply (x : X) :
    pointSpectrumIndexedRelHomeomorph I X x = pointSpectrumMap X x :=
  pointSpectrumHomeomorph_apply x

@[simp, grind =] lemma pointSpectrumIndexedRelHomeomorph_symm_apply
    (F : BoolProperFilter (CoReg X)) :
    (pointSpectrumIndexedRelHomeomorph I X).symm F = (pointSpectrumHomeomorph X).symm F := rfl
end DiagFreePointSpectrum

section CylindricPointSpectrum
variable {I X : Type*} [TopologicalSpace X] [CylindricUVSpace I X]

/-- On any cylindric upper Vietoris space $X$, `pointSpectrumMap X` preserves and reflects every
diagonal subset $\Delta_{i,k}$. -/
theorem pointSpectrumMap_mem_cylDiag_iff {i k : I} {x : X} :
    pointSpectrumMap X x ∈ BoolProperFilter.cylDiag (I := I) i k ↔
      x ∈ CylindricUVSpace.diag (I := I) i k := by
  rw [BoolProperFilter.mem_cylDiag_iff, mem_pointSpectrumMap_iff, CoReg.mem_diag_iff]

variable (I X) in
/-- Every cylindric upper Vietoris space $X$ is canonically cylindrically relationally
homeomorphic (`CylindricRelHomeomorph`) to `BoolProperFilter (CoReg X)` via
$x \mapsto \mathcal{COREG}_X(x)$. -/
noncomputable def pointSpectrumCylindricRelHomeomorph :
    CylindricRelHomeomorph I X (BoolProperFilter (CoReg X)) where
  toIndexedRelHomeomorph := pointSpectrumIndexedRelHomeomorph I X
  map_diag_iff' {i k x} := by
    change pointSpectrumHomeomorph X x ∈ CylindricUVSpace.diag (I := I) i k ↔
      x ∈ CylindricUVSpace.diag (I := I) i k
    rw [pointSpectrumHomeomorph_apply, BoolProperFilter.cylindricUVSpace_diag_eq,
      pointSpectrumMap_mem_cylDiag_iff]

lemma toIndexedRelHomeomorph_pointSpectrumCylindricRelHomeomorph :
    (pointSpectrumCylindricRelHomeomorph I X).toIndexedRelHomeomorph =
      pointSpectrumIndexedRelHomeomorph I X := rfl

@[simp, grind =] lemma pointSpectrumCylindricRelHomeomorph_apply (x : X) :
    pointSpectrumCylindricRelHomeomorph I X x = pointSpectrumMap X x :=
  pointSpectrumHomeomorph_apply x

@[simp, grind =] lemma pointSpectrumCylindricRelHomeomorph_symm_apply
    (F : BoolProperFilter (CoReg X)) :
    (pointSpectrumCylindricRelHomeomorph I X).symm F = (pointSpectrumHomeomorph X).symm F := rfl
end CylindricPointSpectrum
end PointSpectrum
end CylindricProperFilterSpectrum

section CylindricStoneDuality
open CategoryTheory Opposite
universe u v

/-- Contravariant cylindric proper-filter spectrum functor
$\mathrm{Spec}_{\mathrm{CUV}} : (\mathbf{CBA}_I)^{\mathrm{op}} \to \mathbf{CUV}_I$ from
`(CylindricBoolAlgCat.{u, v} I)ᵒᵖ` to `CylindricUVSpaceCat.{u, v} I`, sending $B$ to
`BoolProperFilter B` and $h : A \to B$ to `BoolProperFilter.spectrumCylindricUVMap h`. -/
@[simps! obj map]
def cylindricBoolAlgOpToCylindricUVSpace (I : Type v) :
    (CylindricBoolAlgCat.{u, v} I)ᵒᵖ ⥤ CylindricUVSpaceCat.{u, v} I where
  obj B :=
    CylindricUVSpaceCat.of (I := I) (BoolProperFilter (unop B : CylindricBoolAlgCat.{u, v} I))
  map f := CylindricUVSpaceCat.ofHom
    (BoolProperFilter.spectrumCylindricUVMap (CylindricBoolAlgCat.Hom.hom f.unop))
  map_id _ := CylindricUVSpaceCat.ext fun F ↦ by
    change BoolProperFilter.spectrumCylindricUVMap (CylindricBooleanHom.id I _) F = F
    rw [BoolProperFilter.spectrumCylindricUVMap_id, CylindricUVMap.id_apply]
  map_comp _ _ := CylindricUVSpaceCat.ext fun F ↦ by
    change BoolProperFilter.spectrumCylindricUVMap (CylindricBooleanHom.comp _ _) F = _
    rw [BoolProperFilter.spectrumCylindricUVMap_comp, CylindricUVMap.comp_apply]; rfl

/-- Contravariant compact specialization-regular open functor
$\mathcal{COREG} : \mathbf{CUV}_I \to (\mathbf{CBA}_I)^{\mathrm{op}}$ from
`CylindricUVSpaceCat.{u, v} I` to `(CylindricBoolAlgCat.{u, v} I)ᵒᵖ`, sending $X$ to `CoReg X`
and $g : X \to Y$ to `CylindricUVMap.coRegCylindricHom g`. -/
@[simps! obj map]
def cylindricUVSpaceToCylindricBoolAlgOp (I : Type v) :
    CylindricUVSpaceCat.{u, v} I ⥤ (CylindricBoolAlgCat.{u, v} I)ᵒᵖ where
  obj X := op (CylindricBoolAlgCat.of (I := I) (CoReg X))
  map g := op (CylindricBoolAlgCat.ofHom (CylindricUVSpaceCat.Hom.hom g).coRegCylindricHom)
  map_id _ := Quiver.Hom.unop_inj <| CylindricBoolAlgCat.ext fun U ↦ by
    change (CylindricUVMap.id I _).coRegCylindricHom U = U
    rw [CylindricUVMap.coRegCylindricHom_id, CylindricBooleanHom.id_apply]
  map_comp _ _ := Quiver.Hom.unop_inj <| CylindricBoolAlgCat.ext fun U ↦ by
    change ((CylindricUVSpaceCat.Hom.hom _).comp _).coRegCylindricHom U = _
    rw [CylindricUVMap.coRegCylindricHom_comp, CylindricBooleanHom.comp_apply]; rfl

/-- Canonical isomorphism $B \cong \mathcal{COREG}(\mathrm{Spec}_{\mathrm{CUV}}(B))$ in
`CylindricBoolAlgCat I` induced by `BoolProperFilter.basicOpenCylindricEquiv`. -/
noncomputable def basicOpenCylindricBoolAlgIso {I : Type v} (B : CylindricBoolAlgCat.{u, v} I) :
    B ≅ CylindricBoolAlgCat.of (I := I) (CoReg (BoolProperFilter B)) :=
  CylindricBoolAlgCat.Iso.mk (BoolProperFilter.basicOpenCylindricEquiv (I := I))

lemma basicOpenCylindricBoolAlgIso_def {I : Type v} (B : CylindricBoolAlgCat.{u, v} I) :
    basicOpenCylindricBoolAlgIso B =
      CylindricBoolAlgCat.Iso.mk (BoolProperFilter.basicOpenCylindricEquiv (I := I)) := rfl

@[simp, grind =] lemma basicOpenCylindricBoolAlgIso_hom_apply {I : Type v}
    {B : CylindricBoolAlgCat.{u, v} I} (b : B) :
    (basicOpenCylindricBoolAlgIso B).hom b =
      BoolProperFilter.basicOpenCylindricEquiv (I := I) b := rfl

@[simp, grind =] lemma basicOpenCylindricBoolAlgIso_inv_apply {I : Type v}
    {B : CylindricBoolAlgCat.{u, v} I} (U : CoReg (BoolProperFilter B)) :
    (basicOpenCylindricBoolAlgIso B).inv U = BoolProperFilter.basicOpenOrderIso.symm U := rfl

/-- Unit natural isomorphism $\mathbf{1}_{(\mathbf{CBA}_I)^{\mathrm{op}}} \cong
\mathcal{COREG} \circ \mathrm{Spec}_{\mathrm{CUV}}$ of choice-free cylindric Stone duality induced
by `basicOpenCylindricBoolAlgIso`. -/
@[simps! hom_app inv_app]
noncomputable def cylindricUVDualityUnitIso (I : Type v) :
    𝟭 (CylindricBoolAlgCat.{u, v} I)ᵒᵖ ≅
      cylindricBoolAlgOpToCylindricUVSpace.{u, v} I ⋙
        cylindricUVSpaceToCylindricBoolAlgOp.{u, v} I :=
  NatIso.ofComponents
    (fun B ↦ Iso.op (basicOpenCylindricBoolAlgIso (unop B)).symm)
    (fun {X Y} f ↦ by
      have h : ∀ K : CoReg (BoolProperFilter (unop Y : CylindricBoolAlgCat.{u, v} I)),
          f.unop ((basicOpenCylindricBoolAlgIso (unop Y)).inv K) =
            (basicOpenCylindricBoolAlgIso (unop X)).inv
              ((BoolProperFilter.spectrumCylindricUVMap
                (CylindricBoolAlgCat.Hom.hom f.unop)).coRegCylindricHom K) := fun K ↦ by
        apply BoolProperFilter.basicOpenOrderIso.injective
        rw [basicOpenCylindricBoolAlgIso_inv_apply, basicOpenCylindricBoolAlgIso_inv_apply,
          BoolProperFilter.basicOpenOrderIso.apply_symm_apply]
        obtain ⟨b, rfl⟩ := BoolProperFilter.basicOpenOrderIso.surjective K
        refine CoReg.ext fun F ↦ ?_
        simp only [CylindricUVMap.mem_coRegCylindricHom_iff,
          BoolProperFilter.spectrumCylindricUVMap_apply,
          BoolProperFilter.mem_basicOpenOrderIso_iff, BoolProperFilter.mem_comap_iff,
          BoolProperFilter.basicOpenOrderIso.symm_apply_apply]
        rfl
      exact Quiver.Hom.unop_inj (CylindricBoolAlgCat.ext h))

/-- Counit natural isomorphism $\mathrm{Spec}_{\mathrm{CUV}} \circ \mathcal{COREG} \cong
\mathbf{1}_{\mathbf{CUV}_I}$ of choice-free cylindric Stone duality induced by
`pointSpectrumCylindricRelHomeomorph`. -/
@[simps! hom_app inv_app]
noncomputable def cylindricUVDualityCounitIso (I : Type v) :
    cylindricUVSpaceToCylindricBoolAlgOp.{u, v} I ⋙
        cylindricBoolAlgOpToCylindricUVSpace.{u, v} I ≅
      𝟭 (CylindricUVSpaceCat.{u, v} I) :=
  NatIso.ofComponents
    (fun X ↦ (CylindricUVSpaceCat.isoOfCylindricRelHomeomorph (X := X)
      (Y := CylindricUVSpaceCat.of (I := I) (BoolProperFilter (CoReg X)))
      (pointSpectrumCylindricRelHomeomorph I X)).symm)
    (fun {X Y} g ↦ by
      have h : ∀ F : BoolProperFilter (CoReg X),
          (pointSpectrumCylindricRelHomeomorph I Y).symm
            (BoolProperFilter.spectrumCylindricUVMap
              (CylindricUVSpaceCat.Hom.hom g).coRegCylindricHom F) =
          (CylindricUVSpaceCat.Hom.hom g)
            ((pointSpectrumCylindricRelHomeomorph I X).symm F) := fun F ↦
        pointSpectrumMap_injective <| BoolProperFilter.ext fun U ↦ by
          rw [pointSpectrumCylindricRelHomeomorph_symm_apply,
            pointSpectrumMap_pointSpectrumHomeomorph_symm,
            BoolProperFilter.spectrumCylindricUVMap_apply, BoolProperFilter.mem_comap_iff,
            mem_pointSpectrumMap_iff, CylindricBooleanHom.toBoundedLatticeHom_apply,
            ← CylindricUVMap.mem_coRegCylindricHom_iff,
            pointSpectrumCylindricRelHomeomorph_symm_apply,
            pointSpectrumHomeomorph_symm_mem_iff]
      exact CylindricUVSpaceCat.ext h)

/-- McDonald's choice-free categorical cylindric Stone duality
$(\mathbf{CBA}_I)^{\mathrm{op}} \simeq \mathbf{CUV}_I$ between
`(CylindricBoolAlgCat.{u, v} I)ᵒᵖ` and `CylindricUVSpaceCat.{u, v} I`. -/
@[simps functor inverse unitIso counitIso]
noncomputable def cylindricBoolAlgOpEquivCylindricUVSpace (I : Type v) :
    (CylindricBoolAlgCat.{u, v} I)ᵒᵖ ≌ CylindricUVSpaceCat.{u, v} I where
  functor := cylindricBoolAlgOpToCylindricUVSpace.{u, v} I
  inverse := cylindricUVSpaceToCylindricBoolAlgOp.{u, v} I
  unitIso := cylindricUVDualityUnitIso.{u, v} I
  counitIso := cylindricUVDualityCounitIso.{u, v} I
  functor_unitIso_comp B := by
    have h : ∀ F : BoolProperFilter (unop B : CylindricBoolAlgCat.{u, v} I),
        (pointSpectrumCylindricRelHomeomorph I
          (BoolProperFilter (unop B : CylindricBoolAlgCat.{u, v} I))).symm
          (BoolProperFilter.spectrumCylindricUVMap
            (CylindricBoolAlgCat.Hom.hom (basicOpenCylindricBoolAlgIso (unop B)).inv) F) = F :=
      fun F ↦ pointSpectrumMap_injective <| BoolProperFilter.ext fun K ↦ by
        obtain ⟨b, rfl⟩ := BoolProperFilter.basicOpenOrderIso.surjective K
        rw [pointSpectrumCylindricRelHomeomorph_symm_apply,
          pointSpectrumMap_pointSpectrumHomeomorph_symm,
          BoolProperFilter.spectrumCylindricUVMap_apply, BoolProperFilter.mem_comap_iff,
          mem_pointSpectrumMap_iff, CylindricBooleanHom.toBoundedLatticeHom_apply]
        change (basicOpenCylindricBoolAlgIso (unop B)).inv
            (BoolProperFilter.basicOpenOrderIso b) ∈ F ↔
          F ∈ BoolProperFilter.basicOpenOrderIso b
        rw [basicOpenCylindricBoolAlgIso_inv_apply,
          BoolProperFilter.basicOpenOrderIso.symm_apply_apply,
          BoolProperFilter.mem_basicOpenOrderIso_iff]
    exact CylindricUVSpaceCat.ext h

end CylindricStoneDuality

section ConcreteWitnesses

/-- Relational saturation `R.image` along any equivalence relation `R : SetRel α α` is a monadic
existential quantifier (`IsMonadicQuantifier`) on `Set α`. -/
theorem SetRel.isMonadicQuantifier_image {α : Type*} (R : SetRel α α) [R.IsEquiv] :
    IsMonadicQuantifier (R.image : Set α → Set α) :=
  ⟨Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hx, _⟩ ↦ hx,
    fun U ↦ R.self_subset_image U, fun U V ↦ SetRel.image_inter_image R U V⟩

attribute [local instance] setCylindricBooleanAlgebra

/-- Cylindric Boolean algebra homomorphism on `Set (Fin 2 → Bool)` induced by preimage along
uniform negation `g ↦ (i ↦ !g i)`. -/
def negAllCylindricHom :
    CylindricBooleanHom (Fin 2) (Set (Fin 2 → Bool)) (Set (Fin 2 → Bool)) where
  toFun S := (fun (g : Fin 2 → Bool) i ↦ !g i) ⁻¹' S
  map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_top' := rfl; map_bot' := rfl
  map_cylOp' i S := by
    ext f; simp only [Set.mem_preimage]
    change (∃ g ∈ S, ∀ j, j ≠ i → (!f j) = g j) ↔
      ∃ g : Fin 2 → Bool, (fun k ↦ !g k) ∈ S ∧ ∀ j, j ≠ i → f j = g j
    exact ⟨fun ⟨g, hgS, hfg⟩ ↦ ⟨fun k ↦ !g k, by simpa only [Bool.not_not] using hgS,
        fun j hj ↦ by dsimp only; rw [← hfg j hj, Bool.not_not]⟩,
      fun ⟨g, hgS, hfg⟩ ↦ ⟨fun k ↦ !g k, hgS, fun j hj ↦ congrArg (! ·) (hfg j hj)⟩⟩
  map_diag' i k := by
    ext g; simp only [Set.mem_preimage]
    change (!g i) = (!g k) ↔ g i = g k
    exact ⟨Bool.not_inj, fun h ↦ congrArg (! ·) h⟩

lemma negAllCylindricHom_def :
    (negAllCylindricHom : Set (Fin 2 → Bool) → Set (Fin 2 → Bool)) =
      fun S ↦ (fun g i ↦ !g i) ⁻¹' S := rfl

@[simp, grind =] lemma negAllCylindricHom_apply (S : Set (Fin 2 → Bool)) :
    negAllCylindricHom S = (fun g i ↦ !g i) ⁻¹' S := rfl

/-- Bounded-lattice homomorphism on `Set (Fin 2 → Bool)` induced by preimage along coordinate-0
negation `g ↦ (i ↦ if i = 0 then !g 0 else g i)`. -/
def negZeroLatticeHom : BoundedLatticeHom (Set (Fin 2 → Bool)) (Set (Fin 2 → Bool)) where
  toFun S := (fun (g : Fin 2 → Bool) i ↦ if i = 0 then !g 0 else g i) ⁻¹' S
  map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_top' := rfl; map_bot' := rfl

lemma negZeroLatticeHom_def :
    (negZeroLatticeHom : Set (Fin 2 → Bool) → Set (Fin 2 → Bool)) =
      fun S ↦ (fun g i ↦ if i = 0 then !g 0 else g i) ⁻¹' S := rfl

@[simp, grind =] lemma negZeroLatticeHom_apply (S : Set (Fin 2 → Bool)) :
    negZeroLatticeHom S = (fun g i ↦ if i = 0 then !g 0 else g i) ⁻¹' S := rfl

/-- Bounded-lattice homomorphism on `Set (Fin 2 → Bool)` induced by preimage along coordinate swap
`g ↦ (i ↦ g (1 - i))`. -/
def swapCoordLatticeHom : BoundedLatticeHom (Set (Fin 2 → Bool)) (Set (Fin 2 → Bool)) where
  toFun S := (fun (g : Fin 2 → Bool) i ↦ g (1 - i)) ⁻¹' S
  map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_top' := rfl; map_bot' := rfl

lemma swapCoordLatticeHom_def :
    (swapCoordLatticeHom : Set (Fin 2 → Bool) → Set (Fin 2 → Bool)) =
      fun S ↦ (fun g i ↦ g (1 - i)) ⁻¹' S := rfl

@[simp, grind =] lemma swapCoordLatticeHom_apply (S : Set (Fin 2 → Bool)) :
    swapCoordLatticeHom S = (fun g i ↦ g (1 - i)) ⁻¹' S := rfl

namespace BoolProperFilter

private def p00 : Fin 2 → Bool := fun _ ↦ false

private def p10 : Fin 2 → Bool := fun i ↦ if i = 0 then true else false

private lemma singleton_p00_ne_bot : ({p00} : Set (Fin 2 → Bool)) ≠ ⊥ :=
  (Set.singleton_nonempty p00).ne_empty

private lemma singleton_p10_ne_bot : ({p10} : Set (Fin 2 → Bool)) ≠ ⊥ :=
  (Set.singleton_nonempty p10).ne_empty

private lemma singleton_p00_ne_top : ({p00} : Set (Fin 2 → Bool)) ≠ ⊤ := fun h ↦ by
  have hp10 : p10 ∈ ({p00} : Set (Fin 2 → Bool)) := by rw [h]; trivial
  exact Bool.false_ne_true (congrFun hp10 0).symm

private lemma f00_ne_f10 :
    principal singleton_p00_ne_bot ≠ principal singleton_p10_ne_bot := fun h ↦ by
  have hmem : ({p00} : Set (Fin 2 → Bool)) ∈ principal singleton_p10_ne_bot := by
    rw [← h, mem_principal_iff]
  exact Bool.false_ne_true (congrFun ((mem_principal_iff singleton_p10_ne_bot).mp hmem rfl) 0).symm

private lemma f00_rel0_f10 :
    principal singleton_p00_ne_bot ~[cylFilterRel (I := Fin 2) 0]
      principal singleton_p10_ne_bot := by
  refine cylFilterRel_iff_forall_cylOp.mpr fun S ↦ ?_
  rw [mem_principal_iff, mem_principal_iff]
  change ({p00} ⊆ setCylOp (0 : Fin 2) S) ↔ ({p10} ⊆ setCylOp (0 : Fin 2) S)
  simp only [Set.singleton_subset_iff, mem_setCylOp]
  refine ⟨fun ⟨g, hgS, hpg⟩ ↦ ⟨g, hgS, fun j hj ↦ ?_⟩, fun ⟨g, hgS, hpg⟩ ↦ ⟨g, hgS, fun j hj ↦ ?_⟩⟩
  · fin_cases j <;> [exact absurd rfl hj; exact hpg 1 hj]
  · fin_cases j <;> [exact absurd rfl hj; exact hpg 1 hj]

private lemma f00_mem_diag01 :
    principal singleton_p00_ne_bot ∈
      CylindricUVSpace.diag (I := Fin 2) (X := BoolProperFilter (Set (Fin 2 → Bool))) 0 1 := by
  rw [cylindricUVSpace_diag_eq, mem_cylDiag_iff, mem_principal_iff]
  exact fun _ hg ↦ hg ▸ rfl

private lemma cylOp_zero_coord0 : cylOp (I := Fin 2) 0 (setCoordTrue (Fin 2) 0) = ⊤ := by
  simpa only [cylSubst_self] using cylSubst_self_setCoordTrue (Fin 2) 0

private lemma not_f00_rel1_f10 :
    ¬ principal singleton_p00_ne_bot ~[cylFilterRel (I := Fin 2) 1]
      principal singleton_p10_ne_bot := by
  intro h
  have hmem : cylOp (I := Fin 2) 1 (setCoordTrue (Fin 2) 0) ∈ principal singleton_p10_ne_bot :=
    (mem_principal_iff singleton_p10_ne_bot).mpr fun _ hg ↦ hg ▸ ⟨p10, rfl, fun _ _ ↦ rfl⟩
  have h00 := (cylFilterRel_iff_forall_cylOp.mp h (setCoordTrue (Fin 2) 0)).mpr hmem
  obtain ⟨g, hg0, hpg⟩ := (mem_principal_iff singleton_p00_ne_bot).mp h00 rfl
  exact Bool.false_ne_true ((hpg 0 (by decide)).trans hg0)

/-- Concrete $2$-dimensional non-discrete positive witness on
$X_2 := \mathrm{Spec}_{\mathrm{UV}}(\mathcal{P}(\{0, 1\}^2))$ (equipped with
`setCylindricBooleanAlgebra (Fin 2) Bool`): $X_2$ is nontrivial and non-discrete with
$E_0 \neq E_1$, $E_0 \neq \mathrm{id}$ (admitting distinct related points), and
$\emptyset \neq \Delta_{0,1} \neq X_2$. -/
theorem nontrivial_nonDiscrete_cylindricUVSpace_fin2Bool :
    Nontrivial (BoolProperFilter (Set (Fin 2 → Bool))) ∧
      ¬ DiscreteTopology (BoolProperFilter (Set (Fin 2 → Bool))) ∧
      (DiagFreeCylindricUVSpace.rel (I := Fin 2)
        (X := BoolProperFilter (Set (Fin 2 → Bool))) 0 ≠
        DiagFreeCylindricUVSpace.rel (I := Fin 2)
          (X := BoolProperFilter (Set (Fin 2 → Bool))) 1) ∧
      (DiagFreeCylindricUVSpace.rel (I := Fin 2)
        (X := BoolProperFilter (Set (Fin 2 → Bool))) 0 ≠ SetRel.id) ∧
      (∃ x y : BoolProperFilter (Set (Fin 2 → Bool)), x ≠ y ∧
        x ~[DiagFreeCylindricUVSpace.rel (I := Fin 2) 0] y) ∧
      ((∅ : Set (BoolProperFilter (Set (Fin 2 → Bool)))) ≠
        CylindricUVSpace.diag (I := Fin 2) 0 1) ∧
      (CylindricUVSpace.diag (I := Fin 2)
        (X := BoolProperFilter (Set (Fin 2 → Bool))) 0 1 ≠ Set.univ) := by
  refine ⟨⟨⟨_, _, f00_ne_f10⟩⟩,
    not_discreteTopology_of_ne_bot_ne_top singleton_p00_ne_bot singleton_p00_ne_top,
    fun hEq ↦ not_f00_rel1_f10 (by
      have h := f00_rel0_f10
      rwa [← diagFreeCylindricUVSpace_rel_eq, hEq, diagFreeCylindricUVSpace_rel_eq] at h),
    fun hEq ↦ f00_ne_f10 (by
      change (principal singleton_p00_ne_bot, principal singleton_p10_ne_bot) ∈
        (SetRel.id : SetRel _ _)
      rw [← hEq, diagFreeCylindricUVSpace_rel_eq]; exact f00_rel0_f10),
    ⟨_, _, f00_ne_f10, f00_rel0_f10⟩,
    fun hEmp ↦ Set.notMem_empty _ (hEmp.symm ▸ f00_mem_diag01), fun hUniv ↦ ?_⟩
  have h10 : principal singleton_p10_ne_bot ∈
      CylindricUVSpace.diag (I := Fin 2) (X := BoolProperFilter (Set (Fin 2 → Bool))) 0 1 :=
    hUniv ▸ trivial
  rw [cylindricUVSpace_diag_eq, mem_cylDiag_iff, mem_principal_iff] at h10
  exact Bool.false_ne_true (h10 rfl).symm

/-- Non-commuting `IsMonadicUVRel` independence witness on `BoolProperFilter (Set (Fin 3))`: the
partition equivalence relations `{{0, 1}, {2}}` and `{{0}, {1, 2}}` induce monadic upper Vietoris
relations $S_0, S_1$ on the nontrivial, non-discrete upper Vietoris space
$\mathrm{Spec}_{\mathrm{UV}}(\mathcal{P}(\{0, 1, 2\}))$ satisfying
$S_0 \circ S_1 \neq S_1 \circ S_0$. -/
theorem exists_noncommuting_isMonadicUVRel_fin3 :
    Nontrivial (BoolProperFilter (Set (Fin 3))) ∧
      ¬ DiscreteTopology (BoolProperFilter (Set (Fin 3))) ∧
      ∃ S₀ S₁ : SetRel (BoolProperFilter (Set (Fin 3))) (BoolProperFilter (Set (Fin 3))),
        IsMonadicUVRel S₀ ∧ IsMonadicUVRel S₁ ∧ S₀ ○ S₁ ≠ S₁ ○ S₀ := by
  let R₀ : SetRel (Fin 3) (Fin 3) := {p | p.1 = 2 ↔ p.2 = 2}
  let R₁ : SetRel (Fin 3) (Fin 3) := {p | p.1 = 0 ↔ p.2 = 0}
  have _ : R₀.IsEquiv :=
    SetRel.IsEquiv.of_equivalence ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  have _ : R₁.IsEquiv :=
    SetRel.IsEquiv.of_equivalence ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  let m₀ := (SetRel.isMonadicQuantifier_image R₀).monadicBooleanAlgebra
  let m₁ := (SetRel.isMonadicQuantifier_image R₁).monadicBooleanAlgebra
  let S₀ := @monadicFilterRel (Set (Fin 3)) m₀; let S₁ := @monadicFilterRel (Set (Fin 3)) m₁
  have h0ne : ({(0 : Fin 3)} : Set (Fin 3)) ≠ ⊥ := (Set.singleton_nonempty 0).ne_empty
  have h1ne : ({(1 : Fin 3)} : Set (Fin 3)) ≠ ⊥ := (Set.singleton_nonempty 1).ne_empty
  have h2ne : ({(2 : Fin 3)} : Set (Fin 3)) ≠ ⊥ := (Set.singleton_nonempty 2).ne_empty
  have h0nt : ({(0 : Fin 3)} : Set (Fin 3)) ≠ ⊤ := fun h ↦
    (by decide : (1 : Fin 3) ≠ 0) (by rw [← Set.mem_singleton_iff, h]; trivial)
  let F₀ := principal h0ne; let F₁ := principal h1ne; let F₂ := principal h2ne
  have h01 : F₀ ≠ F₁ := fun h ↦ by
    have hm : ({(0 : Fin 3)} : Set (Fin 3)) ∈ F₁ := h ▸ (mem_principal_iff h0ne).mpr le_rfl
    exact (by decide : (1 : Fin 3) ≠ 0) ((mem_principal_iff h1ne).mp hm rfl)
  refine ⟨⟨⟨F₀, F₁, h01⟩⟩, not_discreteTopology_of_ne_bot_ne_top h0ne h0nt,
    S₀, S₁, @isMonadicUVRel_monadicFilterRel (Set (Fin 3)) m₀,
    @isMonadicUVRel_monadicFilterRel (Set (Fin 3)) m₁, fun hcomm ↦ ?_⟩
  have hRel {R : SetRel (Fin 3) (Fin 3)} [R.IsEquiv] {x y : Fin 3}
      (hx : ({x} : Set (Fin 3)) ≠ ⊥) (hy : ({y} : Set (Fin 3)) ≠ ⊥) (hxy : x ~[R] y) :
      principal hx ~[@monadicFilterRel (Set (Fin 3))
        (SetRel.isMonadicQuantifier_image R).monadicBooleanAlgebra] principal hy :=
    (@monadicFilterRel_iff_forall_existsOp (Set (Fin 3))
      (SetRel.isMonadicQuantifier_image R).monadicBooleanAlgebra _ _).mpr fun A ↦ by
      rw [mem_principal_iff, mem_principal_iff]
      change ({x} ⊆ R.image A) ↔ ({y} ⊆ R.image A)
      simp only [Set.singleton_subset_iff, SetRel.mem_image]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, R.trans hax hxy⟩,
        fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, R.trans hay (R.symm hxy)⟩⟩
  have hS₀ : F₀ ~[S₀] F₁ := hRel h0ne h1ne (by decide : (0 : Fin 3) = 2 ↔ (1 : Fin 3) = 2)
  have hS₁ : F₁ ~[S₁] F₂ := hRel h1ne h2ne (by decide : (1 : Fin 3) = 0 ↔ (2 : Fin 3) = 0)
  obtain ⟨β, hβ₁, hβ₀⟩ : (F₀, F₂) ∈ S₁ ○ S₀ := hcomm ▸ ⟨F₁, hS₀, hS₁⟩
  have hR₁0 : R₁.image {(0 : Fin 3)} = {(0 : Fin 3)} := by
    ext x; simp only [SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left]
    change (0 = (0 : Fin 3) ↔ x = 0) ↔ x = 0; simp
  have h0inβ : ({(0 : Fin 3)} : Set (Fin 3)) ∈ β := by
    have h := ((@monadicFilterRel_iff_forall_existsOp (Set (Fin 3)) m₁ F₀ β).mp hβ₁
      {(0 : Fin 3)}).mp ((mem_principal_iff h0ne).mpr (R₁.self_subset_image {(0 : Fin 3)}))
    change R₁.image {(0 : Fin 3)} ∈ β at h; rwa [hR₁0] at h
  have hR₀inF₂ := ((@monadicFilterRel_iff_forall_existsOp (Set (Fin 3)) m₀ β F₂).mp hβ₀
    {(0 : Fin 3)}).mp (β.mem_of_le (R₀.self_subset_image {(0 : Fin 3)}) h0inβ)
  obtain ⟨a, ha, h2⟩ := (mem_principal_iff h2ne).mp hR₀inF₂ rfl
  have ha0 : a = 0 := ha; subst ha0
  exact (by decide : ¬ ((0 : Fin 3) = 2 ↔ (2 : Fin 3) = 2)) h2

/-- Independence of off-diagonal complement disjointness on
$X_2 := \mathrm{Spec}_{\mathrm{UV}}(\mathcal{P}(\{0, 1\}^2))$: the constant diagonal family
$D_{i,k} := X_2$ satisfies `IsCoReg`, symmetry, self-diagonal universality, and off-diagonal
transitivity for `DiagFreeCylindricUVSpace.rel`, yet violates off-diagonal complement disjointness
on `CoReg X₂`. -/
theorem univDiag_satisfies_trans_fails_offDiagDisjoint_fin2Bool :
    let D : Fin 2 → Fin 2 → Set (BoolProperFilter (Set (Fin 2 → Bool))) := fun _ _ ↦ Set.univ
    (∀ i k : Fin 2, IsCoReg (D i k)) ∧ (∀ i k : Fin 2, D i k = D k i) ∧
      (∀ i : Fin 2, D i i = Set.univ) ∧
      (∀ {i k l : Fin 2}, i ≠ k → l ≠ k →
        (DiagFreeCylindricUVSpace.rel (I := Fin 2)
          (X := BoolProperFilter (Set (Fin 2 → Bool))) k).image (D i k ∩ D k l) = D i l) ∧
      ∃ U : CoReg (BoolProperFilter (Set (Fin 2 → Bool))),
        (DiagFreeCylindricUVSpace.rel (I := Fin 2) 0).image (D 0 1 ∩ (U : Set _)) ∩
        (DiagFreeCylindricUVSpace.rel (I := Fin 2) 0).image
          (D 0 1 ∩ specCompl (U : Set _)) ≠ ∅ := by
  refine ⟨fun _ _ ↦ isCoReg_univ, fun _ _ ↦ rfl, fun _ ↦ rfl,
    fun {i k l} _ _ ↦ by rw [Set.inter_self]; exact SetRel.image_univ_of_isRefl _,
    basicOpenOrderIso (setCoordTrue (Fin 2) 0), fun hEmp ↦ ?_⟩
  rw [Set.univ_inter, Set.univ_inter, coe_basicOpenOrderIso_apply, specCompl_basicOpen,
    diagFreeCylindricUVSpace_rel_eq, image_cylFilterRel_basicOpen,
    image_cylFilterRel_basicOpen] at hEmp
  have hF : cylOp (I := Fin 2) 0 (setCoordTrue (Fin 2) 0)ᶜ = ⊤ := by
    rw [compl_setCoordTrue]; simpa only [cylSubst_self] using cylSubst_self_setCoordFalse (Fin 2) 0
  rw [cylOp_zero_coord0, hF, basicOpen_top, Set.inter_self] at hEmp
  exact Set.notMem_empty (principal singleton_p00_ne_bot) (hEmp ▸ trivial)

/-- On $X_2 := \mathrm{Spec}_{\mathrm{UV}}(\mathcal{P}(\{0, 1\}^2))$, proper-filter preimage along
`negAllCylindricHom` (uniform negation `g ↦ (i ↦ !g i)`) is a non-identity cylindric upper
Vietoris map. -/
theorem isCylindricUVMap_comap_negAll_ne_id :
    IsCylindricUVMap (Fin 2) (comap negAllCylindricHom.toBoundedLatticeHom) ∧
      comap negAllCylindricHom.toBoundedLatticeHom ≠ _root_.id := by
  refine ⟨isCylindricUVMap_comap negAllCylindricHom, fun hEq ↦ ?_⟩
  have hF := congrFun hEq (principal singleton_p00_ne_bot)
  have hmem : ({fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) ∈
      comap negAllCylindricHom.toBoundedLatticeHom (principal singleton_p00_ne_bot) := by
    rw [mem_comap_iff, mem_principal_iff]
    intro g hg; rw [Set.mem_singleton_iff] at hg
    rw [CylindricBooleanHom.toBoundedLatticeHom_apply, negAllCylindricHom_apply,
      Set.mem_preimage, Set.mem_singleton_iff, hg]
    exact funext fun _ ↦ rfl
  rw [hF] at hmem
  exact Bool.false_ne_true (congrFun ((mem_principal_iff singleton_p00_ne_bot).mp hmem rfl) 0)

/-- On $X_2 := \mathrm{Spec}_{\mathrm{UV}}(\mathcal{P}(\{0, 1\}^2))$, proper-filter preimage along
`negZeroLatticeHom` (coordinate-0 negation) is an upper Vietoris map commuting with both
coordinate saturation operators $E_0[-]$ and $E_1[-]$ on `CoReg X₂`, yet fails to preserve
$\Delta_{0,1}$ and therefore fails `IsCylindricUVMap`. -/
theorem comap_negZero_comm_rel_not_preimage_diag :
    let f := comap negZeroLatticeHom
    IsUVMap f ∧
      (∀ (i : Fin 2) (U : CoReg (BoolProperFilter (Set (Fin 2 → Bool)))),
        (DiagFreeCylindricUVSpace.rel (I := Fin 2) i).image (f ⁻¹' (U : Set _)) =
          f ⁻¹' (DiagFreeCylindricUVSpace.rel (I := Fin 2) i).image (U : Set _)) ∧
      (f ⁻¹' CylindricUVSpace.diag (I := Fin 2) 0 1 ≠ CylindricUVSpace.diag (I := Fin 2) 0 1) ∧
      ¬ IsCylindricUVMap (Fin 2) f := by
  let φ : (Fin 2 → Bool) → (Fin 2 → Bool) := fun g i ↦ if i = 0 then !g 0 else g i
  have hinv : ∀ g : Fin 2 → Bool, φ (φ g) = g := fun g ↦ funext fun i ↦ by fin_cases i <;> simp [φ]
  have hpres : ∀ (i : Fin 2) (f g : Fin 2 → Bool), (∀ j, j ≠ i → f j = g j) →
      ∀ j, j ≠ i → φ f j = φ g j := fun i f g hfg j hj ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hj | exact hfg 1 hj | exact congrArg (! ·) (hfg 0 hj)
  have hCyl : ∀ (i : Fin 2) (S : Set (Fin 2 → Bool)),
      negZeroLatticeHom (cylOp i S) = cylOp i (negZeroLatticeHom S) := fun i S ↦ by
    ext f; simp only [negZeroLatticeHom_apply, Set.mem_preimage]
    change (∃ g ∈ S, ∀ j, j ≠ i → φ f j = g j) ↔
      ∃ g : Fin 2 → Bool, φ g ∈ S ∧ ∀ j, j ≠ i → f j = g j
    exact ⟨fun ⟨g, hgS, hfg⟩ ↦ ⟨φ g, by rwa [hinv g], fun j hj ↦ by
        simpa only [hinv f] using hpres i (φ f) g hfg j hj⟩,
      fun ⟨g, hgS, hfg⟩ ↦ ⟨φ g, hgS, fun j hj ↦ hpres i f g hfg j hj⟩⟩
  have hComm : ∀ (i : Fin 2) (U : CoReg (BoolProperFilter (Set (Fin 2 → Bool)))),
      (DiagFreeCylindricUVSpace.rel (I := Fin 2) i).image
          (comap negZeroLatticeHom ⁻¹' (U : Set _)) =
        comap negZeroLatticeHom ⁻¹'
          (DiagFreeCylindricUVSpace.rel (I := Fin 2) i).image (U : Set _) := fun i U ↦ by
    obtain ⟨S, hS⟩ := exists_basicOpen_eq_of_isCoReg U.isCoReg
    rw [← hS, diagFreeCylindricUVSpace_rel_eq, preimage_comap_basicOpen,
      image_cylFilterRel_basicOpen, image_cylFilterRel_basicOpen, preimage_comap_basicOpen,
      hCyl i S]
  have hDiag : comap negZeroLatticeHom ⁻¹' CylindricUVSpace.diag (I := Fin 2) 0 1 ≠
      CylindricUVSpace.diag (I := Fin 2) 0 1 := fun hEq ↦ by
    have hpre : principal singleton_p00_ne_bot ∈
        comap negZeroLatticeHom ⁻¹' CylindricUVSpace.diag (I := Fin 2) 0 1 :=
      hEq.symm ▸ f00_mem_diag01
    rw [Set.mem_preimage, cylindricUVSpace_diag_eq, mem_cylDiag_iff, mem_comap_iff,
      mem_principal_iff] at hpre
    exact Bool.false_ne_true (hpre rfl).symm
  exact ⟨isUVMap_comap negZeroLatticeHom, hComm, hDiag, fun hC ↦ hDiag (hC.preimage_diag 0 1)⟩

/-- On $X_2 := \mathrm{Spec}_{\mathrm{UV}}(\mathcal{P}(\{0, 1\}^2))$, proper-filter preimage along
`swapCoordLatticeHom` (swapping coordinates $0$ and $1$) is an upper Vietoris map preserving all
diagonal subsets $\Delta_{i,k}$, yet fails to commute with $E_0[-]$ on `CoReg X₂` and therefore
fails `IsCylindricUVMap`. -/
theorem comap_swapCoord_preimage_diag_not_comm_rel :
    let f := comap swapCoordLatticeHom
    IsUVMap f ∧
      (∀ i k : Fin 2, f ⁻¹' CylindricUVSpace.diag (I := Fin 2) i k =
        CylindricUVSpace.diag (I := Fin 2) i k) ∧
      (∃ U : CoReg (BoolProperFilter (Set (Fin 2 → Bool))),
        (DiagFreeCylindricUVSpace.rel (I := Fin 2) 0).image (f ⁻¹' (U : Set _)) ≠
          f ⁻¹' (DiagFreeCylindricUVSpace.rel (I := Fin 2) 0).image (U : Set _)) ∧
      ¬ IsCylindricUVMap (Fin 2) f := by
  have hDiag : ∀ i k : Fin 2,
      comap swapCoordLatticeHom ⁻¹' CylindricUVSpace.diag (I := Fin 2) i k =
        CylindricUVSpace.diag (I := Fin 2) i k := fun i k ↦ by
    rw [cylindricUVSpace_diag_eq, cylDiag_def, preimage_comap_basicOpen]
    congr 1; ext g; rw [swapCoordLatticeHom_apply, Set.mem_preimage]
    change (g (1 - i) = g (1 - k)) ↔ g i = g k
    fin_cases i <;> fin_cases k <;> simp [eq_comm]
  have hNotComm : (DiagFreeCylindricUVSpace.rel (I := Fin 2) 0).image
        (comap swapCoordLatticeHom ⁻¹' (basicOpenOrderIso (setCoordTrue (Fin 2) 1) : Set _)) ≠
      comap swapCoordLatticeHom ⁻¹'
        (DiagFreeCylindricUVSpace.rel (I := Fin 2) 0).image
          (basicOpenOrderIso (setCoordTrue (Fin 2) 1) : Set _) := fun hEq ↦ by
    rw [coe_basicOpenOrderIso_apply, diagFreeCylindricUVSpace_rel_eq, preimage_comap_basicOpen,
      image_cylFilterRel_basicOpen, image_cylFilterRel_basicOpen,
      preimage_comap_basicOpen] at hEq
    have hSwap : swapCoordLatticeHom (setCoordTrue (Fin 2) 1) = setCoordTrue (Fin 2) 0 := by
      ext g; simp only [swapCoordLatticeHom_apply, Set.mem_preimage, mem_setCoordTrue]; rfl
    have hFixed : cylOp (I := Fin 2) 0 (setCoordTrue (Fin 2) 1) = setCoordTrue (Fin 2) 1 := by
      ext g
      exact ⟨fun ⟨h, hh, hgh⟩ ↦ (hgh 1 (by decide)).trans hh, fun hg ↦ ⟨g, hg, fun _ _ ↦ rfl⟩⟩
    rw [hSwap, cylOp_zero_coord0, hFixed, hSwap, basicOpen_top] at hEq
    have h00 : principal singleton_p00_ne_bot ∈ basicOpen (setCoordTrue (Fin 2) 0) :=
      hEq ▸ trivial
    exact Bool.false_ne_true ((mem_principal_iff singleton_p00_ne_bot).mp h00 rfl)
  exact ⟨isUVMap_comap swapCoordLatticeHom, hDiag,
    ⟨basicOpenOrderIso (setCoordTrue (Fin 2) 1), hNotComm⟩,
    fun hC ↦ hNotComm (hC.image_preimage 0 (basicOpenOrderIso (setCoordTrue (Fin 2) 1)))⟩
end BoolProperFilter
end ConcreteWitnesses
