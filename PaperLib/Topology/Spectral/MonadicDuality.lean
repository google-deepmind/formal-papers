module

public import PaperLib.Topology.Spectral.MonadicSpace
public import PaperLib.Topology.Spectral.ProperFilterSpectrum
public import Mathlib.Data.Fintype.Order

/-!
# Choice-Free Monadic Proper-Filter Spectrum and Monadic Stone Duality

This module constructs McDonald's spectral equivalence relation `BoolProperFilter.monadicFilterRel`
($E_B$) on the proper-filter spectrum `BoolProperFilter B` ($\mathrm{Spec}_{\mathrm{UV}}(B)$) of a
Halmos monadic Boolean algebra $B$, proves the cylinder saturation identity
$E_B[\widehat{a}] = \widehat{\exists a}$ (`BoolProperFilter.image_monadicFilterRel_basicOpen`)
constructively without Zorn's lemma or ultrafilters via the explicit witness filter
`BoolProperFilter.monadicWitnessFilter`, equips `BoolProperFilter B` with its canonical
`MonadicUVSpace` structure (`BoolProperFilter.instMonadicUVSpace`) sharing
`BoolProperFilter.instUVSpace` definitionally, upgrades `BoolProperFilter.basicOpenOrderIso` to the
monadic Boolean algebra isomorphism `BoolProperFilter.basicOpenMonadicEquiv`, upgrades
`pointSpectrumHomeomorph` to the monadic relational homeomorphism
`pointSpectrumMonadicRelHomeomorph`, proves contravariant spectral functoriality
(`BoolProperFilter.isMonadicUVMap_comap`, `BoolProperFilter.spectrumMonadicUVMap`), assembles
McDonald's choice-free categorical monadic Stone duality $\mathbf{MBA}^{\mathrm{op}} \simeq
\mathbf{MUV}$ (`monadicBoolAlgOpEquivMonadicUVSpace`), and establishes concrete nontrivial positive
and negative models on Halmos functional algebras $2^{2^2}$, $2^2$, and $\mathcal{P}(\{0, 1\})$.

## Main declarations

- `BoolProperFilter.monadicFilterRel`, `BoolProperFilter.instIsEquivMonadicFilterRel`,
  `BoolProperFilter.monadicFilterRel_iff_forall_existsOp`, `BoolProperFilter.monadicWitnessFilter`,
  `BoolProperFilter.self_mem_monadicWitnessFilter`,
  `BoolProperFilter.monadicFilterRel_monadicWitnessFilter`,
  `BoolProperFilter.image_monadicFilterRel_basicOpen`: spectral equivalence relation $E_B$,
  constructive witness filter $\alpha_{a,\beta}$, and Zorn-free cylinder saturation
  $E_B[\widehat{a}] = \widehat{\exists a}$.
- `BoolProperFilter.isMonadicUVRel_monadicFilterRel`, `BoolProperFilter.instMonadicUVSpace`,
  `BoolProperFilter.basicOpenMonadicEquiv`, `BoolProperFilter.isMonadicUVMap_comap`,
  `BoolProperFilter.spectrumMonadicUVMap`: monadic upper Vietoris structure on `BoolProperFilter B`,
  representation isomorphism $B \simeq \mathcal{COREG}(\mathrm{Spec}_{\mathrm{MUV}}(B))$, and
  contravariant action of `MonadicBooleanHom` on proper-filter spectra.
- `pointSpectrumMap_rel_iff`, `pointSpectrumMonadicRelHomeomorph`: spatial evaluation relational
  homeomorphism $(X, S) \simeq \mathrm{Spec}_{\mathrm{MUV}}(\mathcal{COREG}(X))$.
- `monadicBoolAlgOpToMonadicUVSpace`, `monadicUVSpaceToMonadicBoolAlgOp`,
  `basicOpenMonadicBoolAlgIso`, `monadicUVDualityUnitIso`, `monadicUVDualityCounitIso`,
  `monadicBoolAlgOpEquivMonadicUVSpace`: McDonald's choice-free categorical monadic Stone duality
  $\mathbf{MBA}^{\mathrm{op}} \simeq \mathbf{MUV}$.
- `constPostcompMonadicHom`, `evalTrueBoundedLatticeHom`,
  `BoolProperFilter.exists_nontrivial_functional_monadicUVSpace`,
  `BoolProperFilter.exists_nontrivial_not_isMonadicUVRel_fin2`,
  `BoolProperFilter.exists_nontrivial_isEmpty_equiv_isMonadicUVMap`,
  `BoolProperFilter.exists_nontrivial_isUVMap_comap_not_isMonadicUVMap`: concrete nontrivial
  spectrum models and non-examples.

## References

* Joseph McDonald, *Monadic and cylindric expansions of bounded implication algebras*,
  arXiv:2606.03400 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TopologicalSpace
open scoped SetRel

section MonadicProperFilterSpectrum

namespace BoolProperFilter

section Spectrum

variable {B : Type*} [MonadicBooleanAlgebra B]

/-- McDonald's spectral equivalence relation $E_B$ on $\mathrm{Spec}_{\mathrm{UV}}(B)$
(`BoolProperFilter B`) for a monadic Boolean algebra $B$, defined by equality of direct
`existsOp`-images $\{\exists x \mid x \in \alpha\} = \{\exists x \mid x \in \beta\}$. -/
def monadicFilterRel : SetRel (BoolProperFilter B) (BoolProperFilter B) :=
  {p | existsOp '' (p.1 : Set B) = existsOp '' (p.2 : Set B)}

/-- Definitional expansion of `BoolProperFilter.monadicFilterRel`. -/
lemma monadicFilterRel_def :
    monadicFilterRel (B := B) =
      {p | existsOp '' (p.1 : Set B) = existsOp '' (p.2 : Set B)} := rfl

/-- Proper filters `α` and `β` are related by `monadicFilterRel` iff their `existsOp`-images
coincide. -/
@[simp, grind =]
lemma mem_monadicFilterRel_iff {α β : BoolProperFilter B} :
    α ~[monadicFilterRel] β ↔ existsOp '' (α : Set B) = existsOp '' (β : Set B) := Iff.rfl

/-- `BoolProperFilter.monadicFilterRel` is an equivalence relation (`SetRel.IsEquiv`) on
`BoolProperFilter B`. -/
instance instIsEquivMonadicFilterRel : (monadicFilterRel (B := B)).IsEquiv :=
  SetRel.IsEquiv.of_equivalence ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quantifier-closed membership characterization of `BoolProperFilter.monadicFilterRel`:
$\alpha \sim_{E_B} \beta$ holds if and only if $\exists a \in \alpha \leftrightarrow
\exists a \in \beta$ for every $a \in B$. -/
theorem monadicFilterRel_iff_forall_existsOp {α β : BoolProperFilter B} :
    α ~[monadicFilterRel] β ↔ ∀ a : B, existsOp a ∈ α ↔ existsOp a ∈ β := by
  rw [mem_monadicFilterRel_iff]
  refine ⟨fun h a ↦ ?_, fun h ↦ Set.ext fun y ↦ ?_⟩
  · have hsub {F G : BoolProperFilter B}
        (hFG : existsOp '' (F : Set B) ⊆ existsOp '' (G : Set B))
        (ha : existsOp a ∈ F) : existsOp a ∈ G := by
      obtain ⟨b, hb, hba⟩ := hFG ⟨existsOp a, ha, rfl⟩
      rw [existsOp_idem] at hba
      exact G.mem_of_le (hba ▸ le_existsOp b) hb
    exact ⟨hsub h.subset, hsub h.symm.subset⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨existsOp a, (h a).mp (α.mem_of_le (le_existsOp a) ha), existsOp_idem a⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨existsOp b, (h b).mpr (β.mem_of_le (le_existsOp b) hb), existsOp_idem b⟩

/-- Constructive (choice-free) proper witness filter
$\alpha_{a,\beta} = \{z \in B \mid \exists b \in \beta,\; a \sqcap \exists b \le z\}$ in
`BoolProperFilter B` inverting relational saturation along `BoolProperFilter.monadicFilterRel`
whenever $\exists a \in \beta$. -/
def monadicWitnessFilter (β : BoolProperFilter B) {a : B} (ha : existsOp a ∈ β) :
    BoolProperFilter B :=
  mk ((Order.IsPFilter.of_def (F := {z : B | ∃ b ∈ β, a ⊓ existsOp b ≤ z})
    ⟨⊤, ⊤, β.top_mem, le_top⟩
    (fun z₁ ⟨b₁, hb₁, hz₁⟩ z₂ ⟨b₂, hb₂, hz₂⟩ ↦
      ⟨z₁ ⊓ z₂, ⟨b₁ ⊓ b₂, β.inf_mem hb₁ hb₂,
        le_inf ((inf_le_inf_left a (existsOp_mono inf_le_left)).trans hz₁)
          ((inf_le_inf_left a (existsOp_mono inf_le_right)).trans hz₂)⟩,
        inf_le_left, inf_le_right⟩)
    (fun h₁₂ ⟨b, hb, hz⟩ ↦ ⟨b, hb, hz.trans h₁₂⟩)).toPFilter)
    (Order.PFilter.isProper_of_notMem (x := ⊥) fun ⟨b, hb, hbot⟩ ↦ by
      have hbot' : a ⊓ existsOp b ≤ ⊥ := hbot
      have hex : existsOp a ⊓ existsOp b ≤ ⊥ := by
        simpa only [existsOp_inf_existsOp, existsOp_bot] using existsOp_mono hbot'
      exact β.bot_notMem (β.mem_of_le hex (β.inf_mem ha (β.mem_of_le (le_existsOp b) hb))))

/-- Underlying carrier set of `BoolProperFilter.monadicWitnessFilter`. -/
lemma monadicWitnessFilter_def (β : BoolProperFilter B) {a : B} (ha : existsOp a ∈ β) :
    (monadicWitnessFilter β ha : Set B) = {z : B | ∃ b ∈ β, a ⊓ existsOp b ≤ z} := rfl

/-- Membership in `monadicWitnessFilter β ha` is witnessed by `b ∈ β` with `a ⊓ existsOp b ≤ z`. -/
@[grind =]
lemma mem_monadicWitnessFilter_iff {β : BoolProperFilter B} {a z : B} {ha : existsOp a ∈ β} :
    z ∈ monadicWitnessFilter β ha ↔ ∃ b ∈ β, a ⊓ existsOp b ≤ z := Iff.rfl

/-- For any proper filter $\beta$ on $B$ and $a \in B$ with $\exists a \in \beta$, the generating
element $a$ belongs to `BoolProperFilter.monadicWitnessFilter β ha`. -/
theorem self_mem_monadicWitnessFilter (β : BoolProperFilter B) {a : B} (ha : existsOp a ∈ β) :
    a ∈ monadicWitnessFilter β ha :=
  ⟨⊤, β.top_mem, inf_le_left⟩

/-- For any proper filter $\beta$ on $B$ and $a \in B$ with $\exists a \in \beta$,
`BoolProperFilter.monadicWitnessFilter β ha` is related to $\beta$ under
`BoolProperFilter.monadicFilterRel`. -/
theorem monadicFilterRel_monadicWitnessFilter (β : BoolProperFilter B) {a : B}
    (ha : existsOp a ∈ β) : monadicWitnessFilter β ha ~[monadicFilterRel] β := by
  refine monadicFilterRel_iff_forall_existsOp.mpr fun x ↦ ?_
  rw [mem_monadicWitnessFilter_iff]
  refine ⟨fun ⟨b, hb, hle⟩ ↦ ?_, fun hx ↦ ⟨existsOp x, hx, ?_⟩⟩
  · have hex : existsOp a ⊓ existsOp b ≤ existsOp x := by
      simpa only [existsOp_inf_existsOp, existsOp_idem] using existsOp_mono hle
    exact β.mem_of_le hex (β.inf_mem ha (β.mem_of_le (le_existsOp b) hb))
  · rw [existsOp_idem]
    exact inf_le_right

/-- Constructive cylinder saturation theorem on `BoolProperFilter B`: relational saturation
`SetRel.image` of `BoolProperFilter.basicOpen a` along `BoolProperFilter.monadicFilterRel` equals
`BoolProperFilter.basicOpen (existsOp a)` ($E_B[\widehat{a}] = \widehat{\exists a}$). -/
@[simp, grind =]
theorem image_monadicFilterRel_basicOpen (a : B) :
    (monadicFilterRel (B := B)).image (basicOpen a) = basicOpen (existsOp a) := by
  ext β
  simp only [SetRel.mem_image, mem_basicOpen_iff]
  exact ⟨fun ⟨α, haα, hrel⟩ ↦
      (monadicFilterRel_iff_forall_existsOp.mp hrel a).mp (α.mem_of_le (le_existsOp a) haα),
    fun haβ ↦ ⟨monadicWitnessFilter β haβ, self_mem_monadicWitnessFilter β haβ,
      monadicFilterRel_monadicWitnessFilter β haβ⟩⟩

/-- On `BoolProperFilter B`, McDonald's spectral equivalence relation
`BoolProperFilter.monadicFilterRel` satisfies `IsMonadicUVRel`. -/
theorem isMonadicUVRel_monadicFilterRel : IsMonadicUVRel (monadicFilterRel (B := B)) := by
  refine isMonadicUVRel_iff.mpr ⟨instIsEquivMonadicFilterRel, fun {U} hU ↦ ?_,
    fun {α β} hnot hEq ↦ hnot ?_⟩
  · obtain ⟨a, rfl⟩ := exists_basicOpen_eq_of_isCoReg hU
    rw [image_monadicFilterRel_basicOpen]
    exact isCoReg_basicOpen (existsOp a)
  · have hsub {F G : BoolProperFilter B}
        (hFG : relImageCoRegFilter (monadicFilterRel (B := B)) F ⊆
          relImageCoRegFilter (monadicFilterRel (B := B)) G)
        {a : B} (ha : existsOp a ∈ F) : existsOp a ∈ G := by
      have hmem : basicOpen (existsOp a) ∈
          relImageCoRegFilter (monadicFilterRel (B := B)) G := by
        refine hFG (mem_relImageCoRegFilter_iff.mpr
          ⟨CoReg.mk (basicOpen (existsOp a)) (isCoReg_basicOpen (existsOp a)),
            (CoReg.mem_mk _ _ _).mpr ha, ?_⟩)
        rw [CoReg.coe_mk, image_monadicFilterRel_basicOpen, existsOp_idem]
      obtain ⟨V, hGV, hV⟩ := mem_relImageCoRegFilter_iff.mp hmem
      rw [← mem_basicOpen_iff, ← hV]
      exact ⟨G, hGV, (monadicFilterRel (B := B)).refl G⟩
    exact monadicFilterRel_iff_forall_existsOp.mpr fun a ↦
      ⟨hsub hEq.subset, hsub hEq.symm.subset⟩

/-- For every monadic Boolean algebra $B$, `BoolProperFilter B` is a monadic upper Vietoris space
(`MonadicUVSpace`) with equivalence relation `BoolProperFilter.monadicFilterRel`, extending
`BoolProperFilter.instUVSpace` definitionally. -/
instance instMonadicUVSpace : MonadicUVSpace (BoolProperFilter B) :=
  isMonadicUVRel_monadicFilterRel.monadicUVSpace

/-- The `MonadicUVSpace.rel` relation on `BoolProperFilter B` is definitionally
`BoolProperFilter.monadicFilterRel`. -/
lemma monadicUVSpace_rel_eq :
    (MonadicUVSpace.rel : SetRel (BoolProperFilter B) (BoolProperFilter B)) =
      monadicFilterRel := rfl

/-- Canonical monadic Boolean algebra isomorphism
$B \simeq \mathcal{COREG}(\mathrm{Spec}_{\mathrm{MUV}}(B))$ upgrading
`BoolProperFilter.basicOpenOrderIso`. -/
noncomputable def basicOpenMonadicEquiv :
    MonadicBooleanEquiv B (CoReg (BoolProperFilter B)) where
  toRelIso := basicOpenOrderIso
  map_existsOp' b := SetLike.ext' <| by
    change (basicOpenOrderIso (existsOp b) : Set (BoolProperFilter B)) =
      ((existsOp (basicOpenOrderIso b) : CoReg (BoolProperFilter B)) :
        Set (BoolProperFilter B))
    rw [coe_basicOpenOrderIso_apply, CoReg.coe_existsOp, coe_basicOpenOrderIso_apply,
      monadicUVSpace_rel_eq, image_monadicFilterRel_basicOpen]

/-- Applying `BoolProperFilter.basicOpenMonadicEquiv` to `b` agrees with `basicOpenOrderIso b`. -/
lemma basicOpenMonadicEquiv_apply (b : B) :
    basicOpenMonadicEquiv b = basicOpenOrderIso b := rfl

/-- Coercing `BoolProperFilter.basicOpenMonadicEquiv b` to `Set (BoolProperFilter B)` gives
`basicOpen b`. -/
@[simp, grind =]
lemma coe_basicOpenMonadicEquiv_apply (b : B) :
    (basicOpenMonadicEquiv b : Set (BoolProperFilter B)) = basicOpen b :=
  coe_basicOpenOrderIso_apply b

/-- A proper filter `F` belongs to `basicOpenMonadicEquiv b` iff `b ∈ F`. -/
@[simp, grind =]
lemma mem_basicOpenMonadicEquiv_iff {b : B} {F : BoolProperFilter B} :
    F ∈ basicOpenMonadicEquiv b ↔ b ∈ F :=
  mem_basicOpenOrderIso_iff

/-- Applying `basicOpenMonadicEquiv.symm` to `U` agrees with `basicOpenOrderIso.symm U`. -/
@[simp, grind =]
lemma basicOpenMonadicEquiv_symm_apply (U : CoReg (BoolProperFilter B)) :
    basicOpenMonadicEquiv.symm U = basicOpenOrderIso.symm U := rfl

end Spectrum

section Comap

variable {A B C : Type*} [MonadicBooleanAlgebra A] [MonadicBooleanAlgebra B]
  [MonadicBooleanAlgebra C]

/-- Contravariant proper-filter preimage along a `MonadicBooleanHom` $h : A \to B$ satisfies
`IsMonadicUVMap`. -/
theorem isMonadicUVMap_comap (h : MonadicBooleanHom A B) :
    IsMonadicUVMap (comap h.toBoundedLatticeHom) := by
  refine isMonadicUVMap_iff.mpr ⟨isUVMap_comap h.toBoundedLatticeHom, fun U ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_basicOpen_eq_of_isCoReg U.isCoReg
  rw [← ha, monadicUVSpace_rel_eq, monadicUVSpace_rel_eq,
    preimage_comap_basicOpen, image_monadicFilterRel_basicOpen,
    image_monadicFilterRel_basicOpen, preimage_comap_basicOpen,
    MonadicBooleanHom.toBoundedLatticeHom_apply, MonadicBooleanHom.toBoundedLatticeHom_apply,
    map_existsOp]

/-- Bundled monadic upper Vietoris map $\mathrm{Spec}_{\mathrm{MUV}}(h)$ induced contravariantly by
a monadic Boolean algebra homomorphism $h : A \to B$. -/
def spectrumMonadicUVMap (h : MonadicBooleanHom A B) :
    MonadicUVMap (BoolProperFilter B) (BoolProperFilter A) :=
  MonadicUVMap.mk (comap h.toBoundedLatticeHom) (isMonadicUVMap_comap h)

/-- Definitional expansion of `BoolProperFilter.spectrumMonadicUVMap`. -/
lemma spectrumMonadicUVMap_def (h : MonadicBooleanHom A B) :
    spectrumMonadicUVMap h =
      MonadicUVMap.mk (comap h.toBoundedLatticeHom) (isMonadicUVMap_comap h) := rfl

/-- Evaluating `spectrumMonadicUVMap h` at `F` yields `comap h.toBoundedLatticeHom F`. -/
@[simp, grind =]
lemma spectrumMonadicUVMap_apply (h : MonadicBooleanHom A B) (F : BoolProperFilter B) :
    spectrumMonadicUVMap h F = comap h.toBoundedLatticeHom F :=
  MonadicUVMap.mk_apply (comap h.toBoundedLatticeHom) (isMonadicUVMap_comap h) F

/-- `BoolProperFilter.spectrumMonadicUVMap` sends `MonadicBooleanHom.id` to `MonadicUVMap.id`. -/
@[simp]
theorem spectrumMonadicUVMap_id :
    spectrumMonadicUVMap (MonadicBooleanHom.id B) = MonadicUVMap.id (BoolProperFilter B) :=
  MonadicUVMap.ext fun F ↦ by
    rw [spectrumMonadicUVMap_apply, MonadicUVMap.id_apply]
    exact ext fun a ↦ by
      simp only [mem_comap_iff, MonadicBooleanHom.toBoundedLatticeHom_apply,
        MonadicBooleanHom.id_apply]

/-- `BoolProperFilter.spectrumMonadicUVMap` reverses composition of monadic Boolean
homomorphisms. -/
@[simp]
theorem spectrumMonadicUVMap_comp (g : MonadicBooleanHom B C) (f : MonadicBooleanHom A B) :
    spectrumMonadicUVMap (g.comp f) = (spectrumMonadicUVMap f).comp (spectrumMonadicUVMap g) :=
  MonadicUVMap.ext fun F ↦ by
    rw [spectrumMonadicUVMap_apply, MonadicUVMap.comp_apply, spectrumMonadicUVMap_apply,
      spectrumMonadicUVMap_apply]
    exact ext fun a ↦ by
      simp only [mem_comap_iff, MonadicBooleanHom.toBoundedLatticeHom_apply,
        MonadicBooleanHom.comp_apply]

end Comap

end BoolProperFilter

section PointSpectrum

variable {X : Type*} [TopologicalSpace X] [MonadicUVSpace X]

/-- On any monadic upper Vietoris space $X$, `pointSpectrumMap X` preserves and reflects the
monadic equivalence relation:
$\psi_X(x) \sim_{E_{\mathcal{COREG}(X)}} \psi_X(y) \leftrightarrow x \sim_S y$. -/
theorem pointSpectrumMap_rel_iff {x y : X} :
    pointSpectrumMap X x ~[BoolProperFilter.monadicFilterRel] pointSpectrumMap X y ↔
      x ~[MonadicUVSpace.rel] y := by
  rw [BoolProperFilter.monadicFilterRel_iff_forall_existsOp,
    MonadicUVSpace.rel_iff_forall_existsOp_mem]
  simp only [mem_pointSpectrumMap_iff]

variable (X) in
/-- Every monadic upper Vietoris space $X$ is canonically monadically relationally homeomorphic
(`MonadicRelHomeomorph`) to `BoolProperFilter (CoReg X)` via $x \mapsto \mathcal{COREG}_X(x)$. -/
noncomputable def pointSpectrumMonadicRelHomeomorph :
    MonadicRelHomeomorph X (BoolProperFilter (CoReg X)) where
  toHomeomorph := pointSpectrumHomeomorph X
  map_rel_iff' {x₁ x₂} := by
    change pointSpectrumHomeomorph X x₁ ~[MonadicUVSpace.rel] pointSpectrumHomeomorph X x₂ ↔
      x₁ ~[MonadicUVSpace.rel] x₂
    rw [pointSpectrumHomeomorph_apply, pointSpectrumHomeomorph_apply,
      BoolProperFilter.monadicUVSpace_rel_eq, pointSpectrumMap_rel_iff]

/-- The underlying `Homeomorph` of `pointSpectrumMonadicRelHomeomorph X` is
`pointSpectrumHomeomorph X`. -/
lemma toHomeomorph_pointSpectrumMonadicRelHomeomorph :
    (pointSpectrumMonadicRelHomeomorph X).toHomeomorph = pointSpectrumHomeomorph X := rfl

/-- Evaluating `pointSpectrumMonadicRelHomeomorph X` at `x` returns `pointSpectrumMap X x`. -/
@[simp, grind =]
lemma pointSpectrumMonadicRelHomeomorph_apply (x : X) :
    pointSpectrumMonadicRelHomeomorph X x = pointSpectrumMap X x :=
  pointSpectrumHomeomorph_apply x

/-- Evaluating `(pointSpectrumMonadicRelHomeomorph X).symm` at `F` agrees with
`(pointSpectrumHomeomorph X).symm F`. -/
@[simp, grind =]
lemma pointSpectrumMonadicRelHomeomorph_symm_apply (F : BoolProperFilter (CoReg X)) :
    (pointSpectrumMonadicRelHomeomorph X).symm F = (pointSpectrumHomeomorph X).symm F := rfl

end PointSpectrum

end MonadicProperFilterSpectrum

section MonadicStoneDuality

open CategoryTheory Opposite

universe u

/-- Contravariant monadic proper-filter spectrum functor $\mathrm{Spec}_{\mathrm{MUV}} :
\mathbf{MBA}^{\mathrm{op}} \to \mathbf{MUV}$ from `(MonadicBoolAlgCat.{u})ᵒᵖ` to
`MonadicUVSpaceCat.{u}`, sending $B$ to `BoolProperFilter B` and $h : A \to B$ to
`BoolProperFilter.spectrumMonadicUVMap h`. -/
@[simps! obj map]
def monadicBoolAlgOpToMonadicUVSpace :
    (MonadicBoolAlgCat.{u})ᵒᵖ ⥤ MonadicUVSpaceCat.{u} where
  obj B := MonadicUVSpaceCat.of (BoolProperFilter (unop B : MonadicBoolAlgCat.{u}))
  map f := MonadicUVSpaceCat.ofHom
    (BoolProperFilter.spectrumMonadicUVMap (MonadicBoolAlgCat.Hom.hom f.unop))
  map_id _ := MonadicUVSpaceCat.ext fun F ↦ by
    change BoolProperFilter.spectrumMonadicUVMap (MonadicBooleanHom.id _) F = F
    rw [BoolProperFilter.spectrumMonadicUVMap_id, MonadicUVMap.id_apply]
  map_comp _ _ := MonadicUVSpaceCat.ext fun F ↦ by
    change BoolProperFilter.spectrumMonadicUVMap (MonadicBooleanHom.comp _ _) F = _
    rw [BoolProperFilter.spectrumMonadicUVMap_comp, MonadicUVMap.comp_apply]
    rfl

/-- Contravariant compact specialization-regular open functor $\mathcal{COREG} :
\mathbf{MUV} \to \mathbf{MBA}^{\mathrm{op}}$ from `MonadicUVSpaceCat.{u}` to
`(MonadicBoolAlgCat.{u})ᵒᵖ`, sending $X$ to `CoReg X` and $g : X \to Y$ to
`MonadicUVMap.coRegMonadicHom g`. -/
@[simps! obj map]
def monadicUVSpaceToMonadicBoolAlgOp :
    MonadicUVSpaceCat.{u} ⥤ (MonadicBoolAlgCat.{u})ᵒᵖ where
  obj X := op (MonadicBoolAlgCat.of (CoReg X))
  map g := op (MonadicBoolAlgCat.ofHom (MonadicUVSpaceCat.Hom.hom g).coRegMonadicHom)
  map_id _ := Quiver.Hom.unop_inj <| MonadicBoolAlgCat.ext fun U ↦ by
    change (MonadicUVMap.id _).coRegMonadicHom U = U
    rw [MonadicUVMap.coRegMonadicHom_id, MonadicBooleanHom.id_apply]
  map_comp _ _ := Quiver.Hom.unop_inj <| MonadicBoolAlgCat.ext fun U ↦ by
    change ((MonadicUVSpaceCat.Hom.hom _).comp _).coRegMonadicHom U = _
    rw [MonadicUVMap.coRegMonadicHom_comp, MonadicBooleanHom.comp_apply]
    rfl

/-- Canonical isomorphism $B \cong \mathcal{COREG}(\mathrm{Spec}_{\mathrm{MUV}}(B))$ in
`MonadicBoolAlgCat` induced by `BoolProperFilter.basicOpenMonadicEquiv`. -/
noncomputable def basicOpenMonadicBoolAlgIso (B : MonadicBoolAlgCat.{u}) :
    B ≅ MonadicBoolAlgCat.of (CoReg (BoolProperFilter B)) :=
  MonadicBoolAlgCat.Iso.mk BoolProperFilter.basicOpenMonadicEquiv

/-- Definitional expansion of `basicOpenMonadicBoolAlgIso`. -/
lemma basicOpenMonadicBoolAlgIso_def (B : MonadicBoolAlgCat.{u}) :
    basicOpenMonadicBoolAlgIso B =
      MonadicBoolAlgCat.Iso.mk BoolProperFilter.basicOpenMonadicEquiv := rfl

/-- Evaluating `(basicOpenMonadicBoolAlgIso B).hom` at `b` gives
`BoolProperFilter.basicOpenMonadicEquiv b`. -/
@[simp, grind =]
lemma basicOpenMonadicBoolAlgIso_hom_apply {B : MonadicBoolAlgCat.{u}} (b : B) :
    (basicOpenMonadicBoolAlgIso B).hom b = BoolProperFilter.basicOpenMonadicEquiv b := rfl

/-- Evaluating `(basicOpenMonadicBoolAlgIso B).inv` at `U` gives
`BoolProperFilter.basicOpenOrderIso.symm U`. -/
@[simp, grind =]
lemma basicOpenMonadicBoolAlgIso_inv_apply {B : MonadicBoolAlgCat.{u}}
    (U : CoReg (BoolProperFilter B)) :
    (basicOpenMonadicBoolAlgIso B).inv U = BoolProperFilter.basicOpenOrderIso.symm U := rfl

/-- Unit natural isomorphism $\mathbf{1}_{\mathbf{MBA}^{\mathrm{op}}} \cong
\mathrm{Spec}_{\mathrm{MUV}} \circ \mathcal{COREG}$ of choice-free monadic Stone duality induced by
`basicOpenMonadicBoolAlgIso`. -/
@[simps! hom_app inv_app]
noncomputable def monadicUVDualityUnitIso :
    𝟭 (MonadicBoolAlgCat.{u})ᵒᵖ ≅
      monadicBoolAlgOpToMonadicUVSpace.{u} ⋙ monadicUVSpaceToMonadicBoolAlgOp.{u} :=
  NatIso.ofComponents
    (fun B ↦ Iso.op (basicOpenMonadicBoolAlgIso (unop B)).symm)
    (fun {X Y} f ↦ by
      have h : ∀ K : CoReg (BoolProperFilter (unop Y : MonadicBoolAlgCat.{u})),
          f.unop ((basicOpenMonadicBoolAlgIso (unop Y)).inv K) =
            (basicOpenMonadicBoolAlgIso (unop X)).inv
              ((BoolProperFilter.spectrumMonadicUVMap
                (MonadicBoolAlgCat.Hom.hom f.unop)).coRegMonadicHom K) := fun K ↦ by
        apply BoolProperFilter.basicOpenOrderIso.injective
        rw [basicOpenMonadicBoolAlgIso_inv_apply, basicOpenMonadicBoolAlgIso_inv_apply,
          BoolProperFilter.basicOpenOrderIso.apply_symm_apply]
        obtain ⟨b, rfl⟩ := BoolProperFilter.basicOpenOrderIso.surjective K
        refine CoReg.ext fun F ↦ ?_
        simp only [MonadicUVMap.mem_coRegMonadicHom_apply_iff,
          BoolProperFilter.spectrumMonadicUVMap_apply, BoolProperFilter.mem_basicOpenOrderIso_iff,
          BoolProperFilter.mem_comap_iff, BoolProperFilter.basicOpenOrderIso.symm_apply_apply]
        rfl
      exact Quiver.Hom.unop_inj (MonadicBoolAlgCat.ext h))

/-- Counit natural isomorphism $\mathcal{COREG} \circ \mathrm{Spec}_{\mathrm{MUV}} \cong
\mathbf{1}_{\mathbf{MUV}}$ of choice-free monadic Stone duality induced by
`pointSpectrumMonadicRelHomeomorph`. -/
@[simps! hom_app inv_app]
noncomputable def monadicUVDualityCounitIso :
    monadicUVSpaceToMonadicBoolAlgOp.{u} ⋙ monadicBoolAlgOpToMonadicUVSpace.{u} ≅
      𝟭 MonadicUVSpaceCat.{u} :=
  NatIso.ofComponents
    (fun X ↦ (MonadicUVSpaceCat.isoOfMonadicRelHomeomorph (X := X)
      (Y := MonadicUVSpaceCat.of (BoolProperFilter (CoReg X)))
      (pointSpectrumMonadicRelHomeomorph X)).symm)
    (fun {X Y} g ↦ by
      have h : ∀ F : BoolProperFilter (CoReg X),
          (pointSpectrumMonadicRelHomeomorph Y).symm
            (BoolProperFilter.spectrumMonadicUVMap
              (MonadicUVSpaceCat.Hom.hom g).coRegMonadicHom F) =
          (MonadicUVSpaceCat.Hom.hom g)
            ((pointSpectrumMonadicRelHomeomorph X).symm F) := fun F ↦
        pointSpectrumMap_injective <| BoolProperFilter.ext fun U ↦ by
          rw [pointSpectrumMonadicRelHomeomorph_symm_apply,
            pointSpectrumMap_pointSpectrumHomeomorph_symm,
            BoolProperFilter.spectrumMonadicUVMap_apply, BoolProperFilter.mem_comap_iff,
            mem_pointSpectrumMap_iff, MonadicBooleanHom.toBoundedLatticeHom_apply,
            ← MonadicUVMap.mem_coRegMonadicHom_apply_iff,
            pointSpectrumMonadicRelHomeomorph_symm_apply, pointSpectrumHomeomorph_symm_mem_iff]
      exact MonadicUVSpaceCat.ext h)

/-- McDonald's choice-free categorical monadic Stone duality
$\mathbf{MBA}^{\mathrm{op}} \simeq \mathbf{MUV}$ between `(MonadicBoolAlgCat.{u})ᵒᵖ` and
`MonadicUVSpaceCat.{u}`. -/
@[simps functor inverse unitIso counitIso]
noncomputable def monadicBoolAlgOpEquivMonadicUVSpace :
    (MonadicBoolAlgCat.{u})ᵒᵖ ≌ MonadicUVSpaceCat.{u} where
  functor := monadicBoolAlgOpToMonadicUVSpace.{u}
  inverse := monadicUVSpaceToMonadicBoolAlgOp.{u}
  unitIso := monadicUVDualityUnitIso.{u}
  counitIso := monadicUVDualityCounitIso.{u}
  functor_unitIso_comp B := by
    have h : ∀ F : BoolProperFilter (unop B : MonadicBoolAlgCat.{u}),
        (pointSpectrumMonadicRelHomeomorph
          (BoolProperFilter (unop B : MonadicBoolAlgCat.{u}))).symm
          (BoolProperFilter.spectrumMonadicUVMap
            (MonadicBoolAlgCat.Hom.hom (basicOpenMonadicBoolAlgIso (unop B)).inv) F) = F :=
      fun F ↦ pointSpectrumMap_injective <| BoolProperFilter.ext fun K ↦ by
        obtain ⟨b, rfl⟩ := BoolProperFilter.basicOpenOrderIso.surjective K
        rw [pointSpectrumMonadicRelHomeomorph_symm_apply,
          pointSpectrumMap_pointSpectrumHomeomorph_symm,
          BoolProperFilter.spectrumMonadicUVMap_apply, BoolProperFilter.mem_comap_iff,
          mem_pointSpectrumMap_iff, MonadicBooleanHom.toBoundedLatticeHom_apply]
        change (basicOpenMonadicBoolAlgIso (unop B)).inv (BoolProperFilter.basicOpenOrderIso b) ∈
            F ↔
          F ∈ BoolProperFilter.basicOpenOrderIso b
        rw [basicOpenMonadicBoolAlgIso_inv_apply,
          BoolProperFilter.basicOpenOrderIso.symm_apply_apply,
          BoolProperFilter.mem_basicOpenOrderIso_iff]
    exact MonadicUVSpaceCat.ext h

end MonadicStoneDuality

section ConcreteModels

attribute [local instance] functionalMonadicBooleanAlgebra

/-- Monadic Boolean algebra homomorphism $2^2 \to 2^{2^2}$ given in curried form by
$f \mapsto (i \mapsto (j \mapsto f(i)))$, corresponding on uncurried functions
$\{0, 1\}^2 \to \{0, 1\}$ to precomposition with the first projection $(i, j) \mapsto i$. -/
def constPostcompMonadicHom : MonadicBooleanHom (Bool → Bool) (Bool → (Bool → Bool)) where
  toFun f b _ := f b
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_existsOp' f := by
    ext b₁ b₂
    have h₁ : existsOp f b₁ = ⨆ x : Bool, f x := rfl
    have h₂ : existsOp (fun b (_ : Bool) ↦ f b) b₁ = ⨆ x : Bool, fun _ : Bool ↦ f x := rfl
    rw [h₁, h₂, iSup_apply]

/-- Definitional expansion of `constPostcompMonadicHom`. -/
lemma constPostcompMonadicHom_def :
    (constPostcompMonadicHom : (Bool → Bool) → Bool → Bool → Bool) = fun f b _ ↦ f b := rfl

/-- Evaluating `constPostcompMonadicHom f` at `(b₁, b₂)` returns `f b₁`. -/
@[simp, grind =]
lemma constPostcompMonadicHom_apply (f : Bool → Bool) (b₁ b₂ : Bool) :
    constPostcompMonadicHom f b₁ b₂ = f b₁ := rfl

/-- Bounded-lattice homomorphism $2^2 \to 2^2$ evaluating at `Bool.true`
($f \mapsto (i \mapsto f(\mathrm{true}))$), which does not commute with `functionalExistsOp`. -/
def evalTrueBoundedLatticeHom : BoundedLatticeHom (Bool → Bool) (Bool → Bool) where
  toFun f _ := f true
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Definitional expansion of `evalTrueBoundedLatticeHom`. -/
lemma evalTrueBoundedLatticeHom_def :
    (evalTrueBoundedLatticeHom : (Bool → Bool) → Bool → Bool) = fun f _ ↦ f true := rfl

/-- Evaluating `evalTrueBoundedLatticeHom f` at `b` returns `f true`. -/
@[simp, grind =]
lemma evalTrueBoundedLatticeHom_apply (f : Bool → Bool) (b : Bool) :
    evalTrueBoundedLatticeHom f b = f true := rfl

namespace BoolProperFilter

private lemma fTrue_ne_bot : (fun b (_ : Bool) ↦ b) ≠ (⊥ : Bool → (Bool → Bool)) := fun h ↦
  absurd (congrFun (congrFun h true) true : true = false) (by decide)

private lemma fNot_ne_bot : (fun b (_ : Bool) ↦ !b) ≠ (⊥ : Bool → (Bool → Bool)) := fun h ↦
  absurd (congrFun (congrFun h false) true : true = false) (by decide)

private lemma constId_ne_bot : Function.const Bool (_root_.id : Bool → Bool) ≠ ⊥ := fun h ↦
  absurd (congrFun (congrFun h true) true : true = false) (by decide)

private lemma constId_ne_top : Function.const Bool (_root_.id : Bool → Bool) ≠ ⊤ := fun h ↦
  absurd (congrFun (congrFun h true) false : false = true) Bool.false_ne_true

private lemma principal_fTrue_ne_principal_fNot :
    principal fTrue_ne_bot ≠ principal fNot_ne_bot := by
  intro h
  have hmem : (fun b (_ : Bool) ↦ b) ∈ principal fNot_ne_bot := by
    rw [← h, mem_principal_iff]
  have hle := ((mem_principal_iff fNot_ne_bot).mp hmem) false true
  exact (by decide : ¬ (true ≤ false)) hle

private lemma monadicFilterRel_principal_fTrue_fNot :
    principal fTrue_ne_bot ~[monadicFilterRel] principal fNot_ne_bot := by
  refine monadicFilterRel_iff_forall_existsOp.mpr fun g ↦ ?_
  rw [mem_principal_iff, mem_principal_iff]
  refine ⟨fun h b c ↦ ?_, fun h b c ↦ ?_⟩
  · cases b with
    | true => exact Bool.false_le _
    | false => exact h true c
  · cases b with
    | false => exact Bool.false_le _
    | true => exact h false c

private lemma not_monadicFilterRel_principal_constId_top :
    ¬ principal constId_ne_bot ~[monadicFilterRel] principal top_ne_bot := by
  intro h
  have hcEq : existsOp (Function.const Bool (_root_.id : Bool → Bool)) =
      Function.const Bool _root_.id := functionalExistsOp_const _root_.id
  have hmem : existsOp (Function.const Bool (_root_.id : Bool → Bool)) ∈
      principal constId_ne_bot := by
    rw [mem_principal_iff, hcEq]
  have htop := (monadicFilterRel_iff_forall_existsOp.mp h _).mp hmem
  rw [mem_principal_iff, hcEq] at htop
  exact (by decide : ¬ (true ≤ false)) (htop true false)

private lemma id_ne_bot_b2 : (_root_.id : Bool → Bool) ≠ ⊥ := fun h ↦
  absurd (congrFun h true : true = false) (by decide)

private lemma nontrivial_boolProperFilter_b2 : Nontrivial (BoolProperFilter (Bool → Bool)) := by
  have not_ne_bot : (! · : Bool → Bool) ≠ ⊥ := fun h ↦
    absurd (congrFun h false : true = false) (by decide)
  refine ⟨⟨principal id_ne_bot_b2, principal not_ne_bot, fun h ↦ ?_⟩⟩
  have hmem : (_root_.id : Bool → Bool) ∈ principal not_ne_bot := by
    rw [← h, mem_principal_iff]
  exact (by decide : ¬ (true ≤ false)) (((mem_principal_iff not_ne_bot).mp hmem) false)

/-- Positive non-vacuity witness on Halmos's functional monadic Boolean algebra $2^{2^2}$:
`BoolProperFilter (Bool → (Bool → Bool))` equipped with `functionalMonadicBooleanAlgebra` is a
nontrivial, non-discrete `MonadicUVSpace` whose equivalence relation `MonadicUVSpace.rel` is
neither equality nor the universal relation. -/
theorem exists_nontrivial_functional_monadicUVSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MonadicUVSpace X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧
        (∃ x y : X, x ≠ y ∧ x ~[MonadicUVSpace.rel (X := X)] y) ∧
        ∃ x y : X, ¬ x ~[MonadicUVSpace.rel (X := X)] y :=
  ⟨BoolProperFilter (Bool → (Bool → Bool)), inferInstance, inferInstance,
    ⟨⟨_, _, principal_fTrue_ne_principal_fNot⟩⟩,
    not_discreteTopology_of_ne_bot_ne_top constId_ne_bot constId_ne_top,
    ⟨_, _, principal_fTrue_ne_principal_fNot, monadicFilterRel_principal_fTrue_fNot⟩,
    ⟨_, _, not_monadicFilterRel_principal_constId_top⟩⟩

/-- Concrete negative witness on `BoolProperFilter (Set (Fin 2))`: the equivalence relation
identifying the two principal ultrafilters ${\uparrow}\{0\}$ and ${\uparrow}\{1\}$ while isolating
the minimum filter ${\uparrow}\mathrm{univ}$ violates `IsCoReg` saturation under `SetRel.image` and
hence fails `IsMonadicUVRel`. -/
theorem exists_nontrivial_not_isMonadicUVRel_fin2 :
    Nontrivial (BoolProperFilter (Set (Fin 2))) ∧
      ¬ DiscreteTopology (BoolProperFilter (Set (Fin 2))) ∧
      ∃ S : SetRel (BoolProperFilter (Set (Fin 2))) (BoolProperFilter (Set (Fin 2))),
        S.IsEquiv ∧
          (∃ U : Set (BoolProperFilter (Set (Fin 2))), IsCoReg U ∧ ¬ IsCoReg (S.image U)) ∧
          ¬ IsMonadicUVRel S := by
  let hUniv : (Set.univ : Set (Fin 2)) ≠ ⊥ := (Set.univ_nonempty (α := Fin 2)).ne_empty
  let hZero : ({(0 : Fin 2)} : Set (Fin 2)) ≠ ⊥ := (Set.singleton_nonempty (0 : Fin 2)).ne_empty
  let Ftop := principal hUniv
  let F0 := principal hZero
  let S : SetRel (BoolProperFilter (Set (Fin 2))) (BoolProperFilter (Set (Fin 2))) :=
    {p | p.1 = Ftop ↔ p.2 = Ftop}
  have hEquiv : S.IsEquiv :=
    SetRel.IsEquiv.of_equivalence ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  let U0 := basicOpen ({(0 : Fin 2)} : Set (Fin 2))
  let U1 := basicOpen ({(1 : Fin 2)} : Set (Fin 2))
  have hNotCoReg : ¬ IsCoReg (S.image U0) := fun hCoReg ↦ by
    have hTopNot : ∀ i : Fin 2, Ftop ∉ basicOpen ({i} : Set (Fin 2)) :=
      fin2_principal_univ_notMem_basicOpen_singleton
    have hF0U0 : F0 ∈ U0 := mem_basicOpen_iff.mpr ((mem_principal_iff hZero).mpr le_rfl)
    have hSub : U0 ∪ U1 ⊆ S.image U0 := fun β hβ ↦
      ⟨F0, hF0U0, ⟨fun h ↦ absurd (h ▸ hF0U0) (hTopNot 0), fun h ↦
        hβ.elim (fun h0 ↦ absurd (h ▸ h0) (hTopNot 0)) (fun h1 ↦ absurd (h ▸ h1) (hTopNot 1))⟩⟩
    have hComplEmpty : specCompl (S.image U0) = ∅ :=
      Set.subset_empty_iff.mp
        ((specCompl_anti hSub).trans_eq specCompl_basicOpen_zero_union_one_fin2)
    have hReg : specCompl (specCompl (S.image U0)) = S.image U0 :=
      isSpecRegularOpen_iff.mp (isCoReg_iff.mp hCoReg).2.2
    have hTopMem : Ftop ∈ S.image U0 := by
      rw [← hReg, hComplEmpty, specCompl_empty]
      trivial
    obtain ⟨α, hαU0, hαTop⟩ := hTopMem
    exact hTopNot 0 ((hαTop.mpr rfl) ▸ hαU0)
  exact ⟨nontrivial_boolProperFilter_fin2, not_discreteTopology_boolProperFilter_fin2, S, hEquiv,
    ⟨U0, isCoReg_basicOpen {(0 : Fin 2)}, hNotCoReg⟩,
    fun hS ↦ hNotCoReg (hS.isCoReg_image (isCoReg_basicOpen {(0 : Fin 2)}))⟩

/-- Positive non-vacuity witness for `IsMonadicUVMap` between non-equinumerous spectra:
`BoolProperFilter.comap constPostcompMonadicHom.toBoundedLatticeHom` is a nonconstant,
non-injective monadic upper Vietoris map between nontrivial, non-discrete monadic proper-filter
spectra admitting no bijection (`IsEmpty (X ≃ Y)`). -/
theorem exists_nontrivial_isEmpty_equiv_isMonadicUVMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : MonadicUVSpace X) (_ : MonadicUVSpace Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ DiscreteTopology X ∧ ¬ DiscreteTopology Y ∧
        IsEmpty (X ≃ Y) ∧
        ∃ f : X → Y, (∃ x₁ x₂ : X, f x₁ ≠ f x₂) ∧ ¬ Function.Injective f ∧ IsMonadicUVMap f := by
  refine ⟨BoolProperFilter (Bool → (Bool → Bool)), BoolProperFilter (Bool → Bool),
    inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨_, _, principal_fTrue_ne_principal_fNot⟩⟩, nontrivial_boolProperFilter_b2,
    not_discreteTopology_of_ne_bot_ne_top constId_ne_bot constId_ne_top,
    not_discreteTopology_of_ne_bot_ne_top id_ne_bot_b2
      (fun h ↦ Bool.false_ne_true (congrFun h false)), ⟨fun e ↦ ?_⟩,
    comap constPostcompMonadicHom.toBoundedLatticeHom,
    ⟨principal fTrue_ne_bot, principal fNot_ne_bot, fun h ↦ ?_⟩,
    fun hinj ↦ ?_, isMonadicUVMap_comap constPostcompMonadicHom⟩
  · let emb : Bool × Bool → BoolProperFilter (Bool → (Bool → Bool)) := fun p ↦
      principal (b := fun i j ↦ (i == p.1) && (j == p.2)) (fun h ↦
        absurd (congrFun (congrFun h p.1) p.2) (by simp))
    have hemb : Function.Injective emb := fun p q h ↦ by
      have hm : (fun i j ↦ (i == p.1) && (j == p.2)) ∈ emb q :=
        h ▸ (mem_principal_iff _).mpr le_rfl
      have hle := ((mem_principal_iff _).mp hm) q.1 q.2
      rcases p with ⟨⟨⟩, ⟨⟩⟩ <;> rcases q with ⟨⟨⟩, ⟨⟩⟩ <;>
        first | rfl | exact absurd hle (by decide)
    classical
    let proj (G : BoolProperFilter (Bool → Bool)) := (decide (_root_.id ∈ G), decide ((! ·) ∈ G))
    have hproj : Function.Injective proj := fun G₁ G₂ h ↦ ext fun g ↦ by
      simp only [proj, Prod.mk.injEq, decide_eq_decide] at h
      rcases ht : g true <;> rcases hf : g false
      · have hg : g = ⊥ := funext fun | true => ht | false => hf
        simp only [hg, bot_notMem]
      · exact (funext fun | true => ht | false => hf : g = (! ·)) ▸ h.2
      · exact (funext fun | true => ht | false => hf : g = _root_.id) ▸ h.1
      · have hg : g = ⊤ := funext fun | true => ht | false => hf
        simp only [hg, top_mem]
    obtain ⟨p, hp⟩ := Finite.injective_iff_surjective.mp
      (hproj.comp (e.injective.comp hemb)) (true, true)
    simp only [Function.comp_apply, proj, Prod.mk.injEq, decide_eq_true_eq] at hp
    have hbot : (_root_.id : Bool → Bool) ⊓ (! ·) = ⊥ := funext fun | true => rfl | false => rfl
    exact (e (emb p)).bot_notMem (hbot ▸ (e (emb p)).inf_mem hp.1 hp.2)
  · have hm : (_root_.id : Bool → Bool) ∈
        comap constPostcompMonadicHom.toBoundedLatticeHom (principal fNot_ne_bot) :=
      h ▸ mem_comap_iff.mpr ((mem_principal_iff _).mpr le_rfl)
    exact (by decide : ¬ (true ≤ false))
      (((mem_principal_iff fNot_ne_bot).mp (mem_comap_iff.mp hm)) false true)
  · have hEq : comap constPostcompMonadicHom.toBoundedLatticeHom (principal constId_ne_bot) =
        comap constPostcompMonadicHom.toBoundedLatticeHom (principal top_ne_bot) :=
      ext fun g ↦ by
        rw [mem_comap_iff, mem_comap_iff, mem_principal_iff, mem_principal_iff]
        exact ⟨fun h b _ ↦ h b true, fun h b c ↦ le_trans (Bool.le_true c) (h b c)⟩
    have hcMem : Function.const Bool (_root_.id : Bool → Bool) ∈ principal top_ne_bot :=
      hinj hEq ▸ (mem_principal_iff constId_ne_bot).mpr le_rfl
    exact constId_ne_top (top_le_iff.mp ((mem_principal_iff top_ne_bot).mp hcMem))

/-- Negative non-tautology witness for `IsMonadicUVMap` on `BoolProperFilter (Bool → Bool)`:
`BoolProperFilter.comap evalTrueBoundedLatticeHom` satisfies `IsUVMap` yet fails
`IsMonadicUVMap`. -/
theorem exists_nontrivial_isUVMap_comap_not_isMonadicUVMap :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MonadicUVSpace X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧
        ∃ f : X → X, IsUVMap f ∧ ¬ IsMonadicUVMap f := by
  refine ⟨BoolProperFilter (Bool → Bool), inferInstance, inferInstance,
    nontrivial_boolProperFilter_b2,
    not_discreteTopology_of_ne_bot_ne_top id_ne_bot_b2
      (fun h ↦ Bool.false_ne_true (congrFun h false)),
    comap evalTrueBoundedLatticeHom, isUVMap_comap evalTrueBoundedLatticeHom, fun hmon ↦ ?_⟩
  let g : Bool → Bool := (! ·)
  have hEq := hmon.image_preimage (basicOpenOrderIso g)
  rw [coe_basicOpenOrderIso_apply, monadicUVSpace_rel_eq, preimage_comap_basicOpen,
    image_monadicFilterRel_basicOpen, image_monadicFilterRel_basicOpen,
    preimage_comap_basicOpen] at hEq
  have hevBot : evalTrueBoundedLatticeHom g = ⊥ := funext fun _ ↦ rfl
  have hexTop : existsOp g = ⊤ := funext fun b ↦ top_unique <| by
    have hex : existsOp g b = ⨆ x : Bool, g x := rfl
    rw [hex]
    exact le_iSup g false
  rw [hevBot, existsOp_bot, basicOpen_bot, hexTop, map_top, basicOpen_top] at hEq
  exact Set.notMem_empty (principal id_ne_bot_b2) (hEq.symm ▸ trivial)

end BoolProperFilter

end ConcreteModels
