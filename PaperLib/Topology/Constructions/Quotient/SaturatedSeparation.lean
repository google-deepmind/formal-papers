module

public import PaperLib.Topology.Constructions.Quotient.Saturation
public import Mathlib.Topology.Separation.Regular

import TauCeti.Topology.Maps.OpenQuotient

/-!
# Topological Quotient Descent and Separation in Saturated Quotients

This module develops the topological descent of saturated subsets along quotient maps and canonical
quotient projections, together with separation characterizations for quotient spaces.

## Main definitions

- `PaperLib.Setoid.HasSaturatedOpenSeparation`: separation of `s`-inequivalent points by disjoint
  `s`-saturated open sets.
- `PaperLib.Topology.finThreeLogicTopology`: three-point topology on `Fin 3` whose closed sets are
  the `PaperLib.Setoid.finThreePartitionSetoid`-saturated subsets.
- `PaperLib.Topology.finThreeQuotientLogicTopology`: coinduced discrete quotient topology on
  `Quotient PaperLib.Setoid.finThreePartitionSetoid`.

## Main results

- `PaperLib.Setoid.IsSaturated.isOpen_image_iff`, `PaperLib.Setoid.IsSaturated.isClosed_image_iff`,
  `PaperLib.Setoid.IsSaturated.isClopen_image_iff`, `PaperLib.Setoid.IsSaturated.frontier_image`:
  topological descent of open, closed, clopen, and frontier operations along quotient and open
  quotient maps.
- `PaperLib.Setoid.IsSaturated.isOpen_image_quotientMk_iff`,
  `PaperLib.Setoid.IsSaturated.isClosed_image_quotientMk_iff`,
  `PaperLib.Setoid.IsSaturated.isClopen_image_quotientMk_iff`: canonical descent equivalences along
  `Quotient.mk s`.
- `PaperLib.Quotient.t1Space_iff_forall_isClosed_equivClass`: `T₁` characterization of `Quotient s`
  by closed equivalence classes.
- `PaperLib.Quotient.t2Space_iff_hasSaturatedOpenSeparation`,
  `PaperLib.Setoid.hasSaturatedOpenSeparation_top`,
  `PaperLib.Setoid.hasSaturatedOpenSeparation_bot_iff`,
  `PaperLib.Setoid.HasSaturatedOpenSeparation.t2Setoid_le`,
  `PaperLib.Setoid.hasSaturatedOpenSeparation_t2Setoid`,
  `PaperLib.Setoid.HasSaturatedOpenSeparation.t4Space_quotient`: Hausdorff, extremal, minimal
  Hausdorff quotient, and compact `T₄` theorems for saturated quotients.
- `PaperLib.Setoid.exists_nontrivial_hasSaturatedOpenSeparation`,
  `PaperLib.Setoid.exists_nontrivial_not_hasSaturatedOpenSeparation`: nontrivial positive and
  negative separation witnesses on `Fin 3`.

## References

- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN 3-88538-006-4.
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann; Addison-Wesley, 1966.
- J. R. Munkres, *Topology*, Prentice Hall, 2000, ISBN 0-13-181629-2.
-/

public section

namespace PaperLib

private lemma isQuotientMap_quotientMk {G : Type*} [TopologicalSpace G] (s : _root_.Setoid G) :
    _root_.Topology.IsQuotientMap (_root_.Quotient.mk s) :=
  ⟨⟨rfl⟩, _root_.Quotient.mk_surjective⟩

private lemma ker_quotientMk {G : Type*} (s : _root_.Setoid G) :
    _root_.Setoid.ker (_root_.Quotient.mk s) = s :=
  _root_.Setoid.ext fun _ _ ↦ _root_.Quotient.eq

namespace Setoid

section QuotientMapDescent

variable {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]

/-- Along a topological quotient map $f : G \to H$, the image $f(U)$ of a $\mathrm{ker}\,
f$-saturated subset $U \subseteq G$ is open in $H$ if and only if $U$ is open in $G$. -/
theorem IsSaturated.isOpen_image_iff {f : G → H} (hf : _root_.Topology.IsQuotientMap f)
    {U : Set G} (hU : IsSaturated (_root_.Setoid.ker f) U) :
    IsOpen (f '' U) ↔ IsOpen U := by
  rw [← hf.isOpen_preimage, hU.preimage_image_of_ker]

/-- Along a topological quotient map $f : G \to H$, the image $f(F)$ of a $\mathrm{ker}\,
f$-saturated subset $F \subseteq G$ is closed in $H$ if and only if $F$ is closed in $G$. -/
theorem IsSaturated.isClosed_image_iff {f : G → H} (hf : _root_.Topology.IsQuotientMap f)
    {F : Set G} (hF : IsSaturated (_root_.Setoid.ker f) F) :
    IsClosed (f '' F) ↔ IsClosed F := by
  rw [← hf.isClosed_preimage, hF.preimage_image_of_ker]

/-- Along a topological quotient map $f : G \to H$, the image $f(U)$ of a $\mathrm{ker}\,
f$-saturated subset $U \subseteq G$ is clopen in $H$ if and only if $U$ is clopen in $G$. -/
theorem IsSaturated.isClopen_image_iff {f : G → H} (hf : _root_.Topology.IsQuotientMap f)
    {U : Set G} (hU : IsSaturated (_root_.Setoid.ker f) U) :
    IsClopen (f '' U) ↔ IsClopen U := by
  rw [← hf.isClopen_preimage, hU.preimage_image_of_ker]

/-- Along an open quotient map $f : G \to H$, the topological frontier of $f(U)$ equals the image
$f(\partial U)$ for every $\mathrm{ker}\, f$-saturated subset $U \subseteq G$. -/
theorem IsSaturated.frontier_image {f : G → H} (hf : IsOpenQuotientMap f) {U : Set G}
    (hU : IsSaturated (_root_.Setoid.ker f) U) :
    frontier (f '' U) = f '' frontier U :=
  hf.frontier_image_of_preimage_image_eq hU.preimage_image_of_ker

end QuotientMapDescent

section QuotientProjectionDescent

variable {G : Type*} [TopologicalSpace G] {s : _root_.Setoid G}

/-- For an $s$-saturated subset $U \subseteq G$, its image under `Quotient.mk s` is open in
`Quotient s` if and only if $U$ is open in $G$. -/
@[simp]
theorem IsSaturated.isOpen_image_quotientMk_iff {U : Set G} (hU : IsSaturated s U) :
    IsOpen (_root_.Quotient.mk s '' U) ↔ IsOpen U :=
  (ker_quotientMk s ▸ hU).isOpen_image_iff (isQuotientMap_quotientMk s)

/-- For an $s$-saturated subset $F \subseteq G$, its image under `Quotient.mk s` is closed in
`Quotient s` if and only if $F$ is closed in $G$. -/
theorem IsSaturated.isClosed_image_quotientMk_iff {F : Set G} (hF : IsSaturated s F) :
    IsClosed (_root_.Quotient.mk s '' F) ↔ IsClosed F :=
  (ker_quotientMk s ▸ hF).isClosed_image_iff (isQuotientMap_quotientMk s)

/-- For an $s$-saturated subset $U \subseteq G$, its image under `Quotient.mk s` is clopen in
`Quotient s` if and only if $U$ is clopen in $G$. -/
@[simp]
theorem IsSaturated.isClopen_image_quotientMk_iff {U : Set G} (hU : IsSaturated s U) :
    IsClopen (_root_.Quotient.mk s '' U) ↔ IsClopen U :=
  (ker_quotientMk s ▸ hU).isClopen_image_iff (isQuotientMap_quotientMk s)

end QuotientProjectionDescent

end Setoid

namespace Quotient

section T1Quotient

variable {G : Type*} [TopologicalSpace G]

/-- The quotient space `Quotient s` is $\mathrm{T}_1$ if and only if every $s$-equivalence class
$\{y \in G \mid s\,x\,y\}$ is closed in $G$. -/
theorem t1Space_iff_forall_isClosed_equivClass (s : _root_.Setoid G) :
    T1Space (_root_.Quotient s) ↔ ∀ x : G, IsClosed {y : G | s x y} := by
  have hsingleton :
      T1Space (_root_.Quotient s) ↔
        ∀ q : _root_.Quotient s, IsClosed ({q} : Set (_root_.Quotient s)) :=
    ⟨fun h ↦ h.t1, fun h ↦ ⟨h⟩⟩
  rw [hsingleton, (_root_.Quotient.mk_surjective (s := s)).forall]
  refine forall_congr' fun x ↦ ?_
  have hpre : {y : G | s x y} = _root_.Quotient.mk s ⁻¹' {_root_.Quotient.mk s x} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, _root_.Quotient.eq]
    exact ⟨s.symm', s.symm'⟩
  have himg : _root_.Quotient.mk s '' {y : G | s x y} = {_root_.Quotient.mk s x} := by
    rw [hpre]
    exact Set.image_preimage_eq _ _root_.Quotient.mk_surjective
  have hsat : Setoid.IsSaturated s {y : G | s x y} := by
    rw [hpre]
    exact Setoid.isSaturated_preimage_quotientMk s {_root_.Quotient.mk s x}
  rw [← himg, hsat.isClosed_image_quotientMk_iff]

end T1Quotient

end Quotient

namespace Setoid

section SaturatedOpenSeparation

variable {G : Type*} [TopologicalSpace G]

/-- An equivalence relation $s$ on a topological space $G$ satisfies saturated open separation if
whenever $\neg s\,x\,y$, there exist disjoint $s$-saturated open subsets $U, V \subseteq G$ with
$x \in U$ and $y \in V$. -/
@[expose]
def HasSaturatedOpenSeparation (s : _root_.Setoid G) : Prop :=
  ∀ ⦃x y : G⦄, ¬ s x y →
    ∃ U V : Set G,
      IsOpen U ∧ IsOpen V ∧ IsSaturated s U ∧ IsSaturated s V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

/-- Unfolding equivalence characterizing `PaperLib.Setoid.HasSaturatedOpenSeparation`. -/
theorem hasSaturatedOpenSeparation_iff (s : _root_.Setoid G) :
    HasSaturatedOpenSeparation s ↔
      ∀ ⦃x y : G⦄, ¬ s x y →
        ∃ U V : Set G,
          IsOpen U ∧ IsOpen V ∧ IsSaturated s U ∧ IsSaturated s V ∧
            x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
  Iff.rfl

/-- If $s$ satisfies saturated open separation on $G$, then `Quotient s` is Hausdorff
($\mathrm{T}_2$). -/
theorem HasSaturatedOpenSeparation.t2Space_quotient {s : _root_.Setoid G}
    (hsep : HasSaturatedOpenSeparation s) :
    T2Space (_root_.Quotient s) := by
  refine ⟨(_root_.Quotient.mk_surjective (s := s)).forall₂.mpr fun x y hne ↦ ?_⟩
  have hxy : ¬ s x y := fun h ↦ hne (_root_.Quotient.eq.mpr h)
  rcases hsep hxy with ⟨U, V, hUo, hVo, hUs, hVs, hxU, hyV, hd⟩
  exact ⟨_root_.Quotient.mk s '' U, _root_.Quotient.mk s '' V,
    hUs.isOpen_image_quotientMk_iff.mpr hUo,
    hVs.isOpen_image_quotientMk_iff.mpr hVo,
    Set.mem_image_of_mem _ hxU,
    Set.mem_image_of_mem _ hyV,
    hUs.disjoint_image_quotientMk hd⟩

end SaturatedOpenSeparation

end Setoid

namespace Quotient

section T2QuotientIff

variable {G : Type*} [TopologicalSpace G]

/-- The quotient space `Quotient s` is Hausdorff ($\mathrm{T}_2$) if and only if $s$ satisfies
saturated open separation on $G$. -/
theorem t2Space_iff_hasSaturatedOpenSeparation (s : _root_.Setoid G) :
    T2Space (_root_.Quotient s) ↔ Setoid.HasSaturatedOpenSeparation s := by
  refine ⟨fun ht2 x y hxy ↦ ?_, Setoid.HasSaturatedOpenSeparation.t2Space_quotient⟩
  have hne : _root_.Quotient.mk s x ≠ _root_.Quotient.mk s y :=
    fun h ↦ hxy (_root_.Quotient.eq.mp h)
  rcases ht2.t2 hne with ⟨W₁, W₂, hW₁, hW₂, hxW₁, hyW₂, hd⟩
  exact ⟨_root_.Quotient.mk s ⁻¹' W₁, _root_.Quotient.mk s ⁻¹' W₂,
    hW₁.preimage continuous_quotient_mk',
    hW₂.preimage continuous_quotient_mk',
    Setoid.isSaturated_preimage_quotientMk s W₁,
    Setoid.isSaturated_preimage_quotientMk s W₂,
    hxW₁, hyW₂, hd.preimage (_root_.Quotient.mk s)⟩

end T2QuotientIff

end Quotient

namespace Setoid

section ExtremalAndNormal

/-- The indiscrete equivalence relation $\top$ satisfies saturated open separation on every
topological space $G$. -/
theorem hasSaturatedOpenSeparation_top (G : Type*) [TopologicalSpace G] :
    HasSaturatedOpenSeparation (⊤ : _root_.Setoid G) :=
  fun _ _ h ↦ False.elim (h trivial)

/-- The discrete equivalence relation $\bot$ on $G$ satisfies saturated open separation if and only
if $G$ is Hausdorff ($\mathrm{T}_2$). -/
theorem hasSaturatedOpenSeparation_bot_iff (G : Type*) [TopologicalSpace G] :
    HasSaturatedOpenSeparation (⊥ : _root_.Setoid G) ↔ T2Space G := by
  rw [hasSaturatedOpenSeparation_iff, t2Space_iff]
  refine ⟨fun h x y hne ↦ ?_, fun h x y hne ↦ ?_⟩
  · have hbot : ¬ (⊥ : _root_.Setoid G) x y := by rwa [_root_.Setoid.bot_def]
    rcases h hbot with ⟨U, V, hUo, hVo, _, _, hxU, hyV, hd⟩
    exact ⟨U, V, hUo, hVo, hxU, hyV, hd⟩
  · rw [_root_.Setoid.bot_def] at hne
    rcases h hne with ⟨U, V, hUo, hVo, hxU, hyV, hd⟩
    exact ⟨U, V, hUo, hVo, isSaturated_bot U, isSaturated_bot V, hxU, hyV, hd⟩

/-- Every equivalence relation $s$ satisfying saturated open separation on $G$ contains the minimal
Hausdorff quotient relation `t2Setoid G`. -/
theorem HasSaturatedOpenSeparation.t2Setoid_le {G : Type*} [TopologicalSpace G]
    {s : _root_.Setoid G} (hsep : HasSaturatedOpenSeparation s) :
    t2Setoid G ≤ s :=
  fun _ _ hxy ↦ T2Quotient.mk_eq.mp (_root_.Quotient.eq.mpr hxy) s hsep.t2Space_quotient

/-- The minimal Hausdorff quotient equivalence relation `t2Setoid G` satisfies saturated open
separation on every topological space $G$. -/
theorem hasSaturatedOpenSeparation_t2Setoid (G : Type*) [TopologicalSpace G] :
    HasSaturatedOpenSeparation (t2Setoid G) :=
  (Quotient.t2Space_iff_hasSaturatedOpenSeparation (t2Setoid G)).mp
    (inferInstanceAs (T2Space (T2Quotient G)))

/-- On a compact topological space $G$, every quotient `Quotient s` by an equivalence relation $s$
satisfying saturated open separation is normal ($\mathrm{T}_4$). -/
theorem HasSaturatedOpenSeparation.t4Space_quotient {G : Type*} [TopologicalSpace G]
    [CompactSpace G] {s : _root_.Setoid G} (hsep : HasSaturatedOpenSeparation s) :
    T4Space (_root_.Quotient s) := by
  have : T2Space (_root_.Quotient s) := hsep.t2Space_quotient
  infer_instance

end ExtremalAndNormal

end Setoid

section FinThreeWitness

namespace Topology

/-- Topology on $\mathrm{Fin}\, 3$ whose closed subsets are precisely the subsets saturated under
`PaperLib.Setoid.finThreePartitionSetoid`. -/
@[instance_reducible]
def finThreeLogicTopology : TopologicalSpace (Fin 3) :=
  TopologicalSpace.ofClosed {F : Set (Fin 3) | Setoid.IsSaturated Setoid.finThreePartitionSetoid F}
    (Setoid.isSaturated_empty Setoid.finThreePartitionSetoid)
    (fun _ h𝒜 ↦ Setoid.isSaturated_sInter Setoid.finThreePartitionSetoid h𝒜)
    (fun _ h₁ _ h₂ ↦ h₁.union h₂)

/-- A subset $U \subseteq \mathrm{Fin}\, 3$ is open in `PaperLib.Topology.finThreeLogicTopology` if
and only if $U$ is saturated under `PaperLib.Setoid.finThreePartitionSetoid`. -/
@[simp]
theorem isOpen_finThreeLogicTopology_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) finThreeLogicTopology U ↔
      Setoid.IsSaturated Setoid.finThreePartitionSetoid U := by
  change Setoid.IsSaturated Setoid.finThreePartitionSetoid Uᶜ ↔
    Setoid.IsSaturated Setoid.finThreePartitionSetoid U
  exact Setoid.isSaturated_compl_iff Setoid.finThreePartitionSetoid U

/-- A subset $F \subseteq \mathrm{Fin}\, 3$ is closed in `PaperLib.Topology.finThreeLogicTopology`
if and only if $F$ is saturated under `PaperLib.Setoid.finThreePartitionSetoid`. -/
theorem isClosed_finThreeLogicTopology_iff {F : Set (Fin 3)} :
    @IsClosed (Fin 3) finThreeLogicTopology F ↔
      Setoid.IsSaturated Setoid.finThreePartitionSetoid F := by
  rw [← @isOpen_compl_iff _ F finThreeLogicTopology, isOpen_finThreeLogicTopology_iff,
    Setoid.isSaturated_compl_iff]

/-- Quotient topology on `Quotient PaperLib.Setoid.finThreePartitionSetoid` coinduced from
`PaperLib.Topology.finThreeLogicTopology`. -/
@[instance_reducible]
def finThreeQuotientLogicTopology :
    TopologicalSpace (_root_.Quotient Setoid.finThreePartitionSetoid) :=
  @instTopologicalSpaceQuotient (Fin 3) Setoid.finThreePartitionSetoid finThreeLogicTopology

/-- Every subset of `Quotient PaperLib.Setoid.finThreePartitionSetoid` is open in
`PaperLib.Topology.finThreeQuotientLogicTopology`. -/
@[simp]
theorem isOpen_finThreeQuotientLogicTopology
    (W : Set (_root_.Quotient Setoid.finThreePartitionSetoid)) :
    @IsOpen (_root_.Quotient Setoid.finThreePartitionSetoid) finThreeQuotientLogicTopology W := by
  let _ : TopologicalSpace (Fin 3) := finThreeLogicTopology
  rw [← (isQuotientMap_quotientMk Setoid.finThreePartitionSetoid).isOpen_preimage,
    isOpen_finThreeLogicTopology_iff]
  exact Setoid.isSaturated_preimage_quotientMk Setoid.finThreePartitionSetoid W

/-- Every subset of `Quotient PaperLib.Setoid.finThreePartitionSetoid` is closed in
`PaperLib.Topology.finThreeQuotientLogicTopology`. -/
@[simp]
theorem isClosed_finThreeQuotientLogicTopology
    (W : Set (_root_.Quotient Setoid.finThreePartitionSetoid)) :
    @IsClosed (_root_.Quotient Setoid.finThreePartitionSetoid) finThreeQuotientLogicTopology W := by
  rw [← @isOpen_compl_iff _ W finThreeQuotientLogicTopology]
  exact isOpen_finThreeQuotientLogicTopology Wᶜ

/-- `PaperLib.Topology.finThreeLogicTopology` is distinct from the discrete topology $\bot$ on
$\mathrm{Fin}\, 3$, since $\{0\}$ is not saturated under `PaperLib.Setoid.finThreePartitionSetoid`
and hence not open. -/
theorem finThreeLogicTopology_ne_bot : finThreeLogicTopology ≠ ⊥ := by
  intro h
  have hopen : @IsOpen (Fin 3) finThreeLogicTopology ({0} : Set (Fin 3)) := by
    rw [h]
    exact @isOpen_discrete (Fin 3) ⊥ ⟨rfl⟩ {0}
  exact Setoid.not_isSaturated_finThreePartitionSetoid_singleton_zero
    (isOpen_finThreeLogicTopology_iff.mp hopen)

/-- `PaperLib.Topology.finThreeLogicTopology` is distinct from the indiscrete topology $\top$ on
$\mathrm{Fin}\, 3$, since $\{2\}$ is a nonempty proper open subset. -/
theorem finThreeLogicTopology_ne_top : finThreeLogicTopology ≠ ⊤ := by
  intro h
  have hopen : @IsOpen (Fin 3) ⊤ ({2} : Set (Fin 3)) := by
    rw [← h, isOpen_finThreeLogicTopology_iff]
    exact Setoid.isSaturated_finThreePartitionSetoid_singleton_two
  rcases (TopologicalSpace.isOpen_top_iff ({2} : Set (Fin 3))).mp hopen with hemp | huniv
  · exact (Set.singleton_nonempty (2 : Fin 3)).ne_empty hemp
  · have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := huniv.symm ▸ Set.mem_univ 0
    exact absurd (Set.mem_singleton_iff.mp h0) (by decide)

/-- The singleton $\{[2]\}$ is open in `Quotient PaperLib.Setoid.finThreePartitionSetoid` equipped
with `PaperLib.Topology.finThreeQuotientLogicTopology`. -/
theorem isOpen_finThreeQuotient_singleton_two :
    @IsOpen (_root_.Quotient Setoid.finThreePartitionSetoid) finThreeQuotientLogicTopology
      {_root_.Quotient.mk Setoid.finThreePartitionSetoid 2} :=
  isOpen_finThreeQuotientLogicTopology {_root_.Quotient.mk Setoid.finThreePartitionSetoid 2}

end Topology

namespace Setoid

/-- On $\mathrm{Fin}\, 3$ equipped with `PaperLib.Topology.finThreeLogicTopology`,
`PaperLib.Setoid.finThreePartitionSetoid` satisfies saturated open separation via the clopen
partition $\{2\}$ and $\{2\}^c$. -/
theorem hasSaturatedOpenSeparation_finThreePartitionSetoid :
    @HasSaturatedOpenSeparation (Fin 3) Topology.finThreeLogicTopology
      finThreePartitionSetoid := by
  let _ : TopologicalSpace (Fin 3) := Topology.finThreeLogicTopology
  intro x y hxy
  rw [finThreePartitionSetoid_rel] at hxy
  have hsat2 : IsSaturated finThreePartitionSetoid ({2} : Set (Fin 3)) :=
    isSaturated_finThreePartitionSetoid_singleton_two
  have hsat2c : IsSaturated finThreePartitionSetoid ({2} : Set (Fin 3))ᶜ := hsat2.compl
  by_cases hx : x = 2
  · have hy : y ≠ 2 := fun hy ↦ hxy ⟨fun _ ↦ hy, fun _ ↦ hx⟩
    exact ⟨{2}, ({2} : Set (Fin 3))ᶜ,
      Topology.isOpen_finThreeLogicTopology_iff.mpr hsat2,
      Topology.isOpen_finThreeLogicTopology_iff.mpr hsat2c,
      hsat2, hsat2c, Set.mem_singleton_iff.mpr hx,
      Set.mem_compl_singleton_iff.mpr hy, disjoint_compl_right⟩
  · have hy : y = 2 := by
      by_contra hy
      exact hxy ⟨fun h ↦ False.elim (hx h), fun h ↦ False.elim (hy h)⟩
    exact ⟨({2} : Set (Fin 3))ᶜ, {2},
      Topology.isOpen_finThreeLogicTopology_iff.mpr hsat2c,
      Topology.isOpen_finThreeLogicTopology_iff.mpr hsat2,
      hsat2c, hsat2, Set.mem_compl_singleton_iff.mpr hx,
      Set.mem_singleton_iff.mpr hy, disjoint_compl_left⟩

/-- On $\mathrm{Fin}\, 3$ equipped with `PaperLib.Topology.finThreeLogicTopology`, the discrete
equivalence relation $\bot$ fails saturated open separation since $0 \ne 1$ share every open
neighborhood. -/
theorem not_hasSaturatedOpenSeparation_bot_finThreeLogicTopology :
    ¬ @HasSaturatedOpenSeparation (Fin 3) Topology.finThreeLogicTopology ⊥ := by
  let _ : TopologicalSpace (Fin 3) := Topology.finThreeLogicTopology
  intro hsep
  have h01_ne : ¬ (⊥ : _root_.Setoid (Fin 3)) 0 1 := by
    rw [_root_.Setoid.bot_def]
    decide
  rcases hsep h01_ne with ⟨U, V, hUo, _, _, _, hxU, hyV, hd⟩
  have hUsat : IsSaturated finThreePartitionSetoid U :=
    Topology.isOpen_finThreeLogicTopology_iff.mp hUo
  have h01_rel : finThreePartitionSetoid 0 1 := by
    rw [finThreePartitionSetoid_rel]
    decide
  have h1U : (1 : Fin 3) ∈ U := isSaturated_iff.mp hUsat h01_rel hxU
  exact Set.disjoint_left.mp hd h1U hyV

end Setoid

namespace Topology

/-- `Quotient PaperLib.Setoid.finThreePartitionSetoid` equipped with
`PaperLib.Topology.finThreeQuotientLogicTopology` is Hausdorff ($\mathrm{T}_2$). -/
theorem t2Space_quotient_finThreePartitionSetoid :
    @T2Space (_root_.Quotient Setoid.finThreePartitionSetoid) finThreeQuotientLogicTopology := by
  let _ : TopologicalSpace (Fin 3) := finThreeLogicTopology
  exact Setoid.hasSaturatedOpenSeparation_finThreePartitionSetoid.t2Space_quotient

/-- `Quotient PaperLib.Setoid.finThreePartitionSetoid` equipped with
`PaperLib.Topology.finThreeQuotientLogicTopology` is normal ($\mathrm{T}_4$). -/
theorem t4Space_quotient_finThreePartitionSetoid :
    @T4Space (_root_.Quotient Setoid.finThreePartitionSetoid) finThreeQuotientLogicTopology := by
  let _ : TopologicalSpace (Fin 3) := finThreeLogicTopology
  exact Setoid.hasSaturatedOpenSeparation_finThreePartitionSetoid.t4Space_quotient

end Topology

namespace Setoid

/-- Positive nontrivial witness for `PaperLib.Setoid.HasSaturatedOpenSeparation`: on the nontrivial
carrier $\mathrm{Fin}\, 3$, `PaperLib.Topology.finThreeLogicTopology` is neither discrete nor
indiscrete, and the non-top equivalence relation `PaperLib.Setoid.finThreePartitionSetoid`
satisfies saturated open separation. -/
theorem exists_nontrivial_hasSaturatedOpenSeparation :
    ∃ (G : Type) (_ : Nontrivial G) (τ : TopologicalSpace G) (s : _root_.Setoid G),
      τ ≠ ⊥ ∧ τ ≠ ⊤ ∧ s ≠ ⊤ ∧ @HasSaturatedOpenSeparation G τ s := by
  refine ⟨Fin 3, inferInstance, Topology.finThreeLogicTopology, finThreePartitionSetoid,
    Topology.finThreeLogicTopology_ne_bot, Topology.finThreeLogicTopology_ne_top, ?_,
    hasSaturatedOpenSeparation_finThreePartitionSetoid⟩
  intro htop
  exact not_finThreePartitionSetoid_zero_two (htop ▸ trivial)

/-- Negative nontrivial witness for `PaperLib.Setoid.HasSaturatedOpenSeparation`: on the nontrivial
carrier $\mathrm{Fin}\, 3$ equipped with `PaperLib.Topology.finThreeLogicTopology`, $\bot$ fails
saturated open separation. -/
theorem exists_nontrivial_not_hasSaturatedOpenSeparation :
    ∃ (G : Type) (_ : Nontrivial G) (τ : TopologicalSpace G) (s : _root_.Setoid G),
      ¬ @HasSaturatedOpenSeparation G τ s :=
  ⟨Fin 3, inferInstance, Topology.finThreeLogicTopology, ⊥,
    not_hasSaturatedOpenSeparation_bot_finThreeLogicTopology⟩

end Setoid

end FinThreeWitness

end PaperLib
