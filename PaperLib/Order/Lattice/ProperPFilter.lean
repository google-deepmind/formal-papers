module

public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.Topology.Order.Category.FrameAdjunction

/-!
# Proper Order Filters on Preorders and Frames

This module develops proper order filters `Order.ProperPFilter L` on preorders and frames with
bottom `⊥`, providing principal proper filters, the meshing relation `MeshSet`/`Mesh`, common
upper-bound joins `supOfMesh`, Zorn maximal extensions `IsMaximal` (`exists_le_isMaximal`),
nonempty intersections `sInfOfNonempty`, the double-negation filter coarsening `doubleStar`,
preimage filters `comap` along frame homomorphisms, locale point filters `ofFrameHom`, and the
equivalence between `ProperPFilter (Set X)` and proper (`NeBot`) set-theoretic filters `Filter X`.

## Main declarations

- `Order.ProperPFilter`, `Order.ProperPFilter.ext`, `Order.ProperPFilter.ofPFilter`,
  `Order.ProperPFilter.principal`: proper order filters and principal proper filters.
- `Order.ProperPFilter.IsMaximal`, `Order.ProperPFilter.exists_le_isMaximal`: maximal proper
  filters and Zorn's lemma extension.
- `Order.ProperPFilter.MeshSet`, `Order.ProperPFilter.Mesh`, `Order.ProperPFilter.supOfMesh`,
  `Order.ProperPFilter.IsMaximal.le_of_mesh`: meshing filters and least common upper bounds.
- `Order.ProperPFilter.sInfOfNonempty`: nonempty intersections of proper filters.
- `Order.ProperPFilter.doubleStar`, `Order.ProperPFilter.doubleStar_le`,
  `Order.ProperPFilter.doubleStar_idem`, `Order.ProperPFilter.doubleStar_principal`,
  `Order.ProperPFilter.comap`, `Order.ProperPFilter.ofFrameHom`: frame double-negation filters,
  homomorphism comaps, and locale point filters.
- `Order.ProperPFilter.toFilter`, `Order.ProperPFilter.ofFilter`,
  `Order.ProperPFilter.toFilter_sInfOfNonempty`, `Order.ProperPFilter.ofFilter_sSup`: bridge
  between `ProperPFilter (Set X)` and proper `Filter X`.

## Formalization notes

None.

## References

* Frédéric Mynard, *On (pre)-approach spaces within convergence approach spaces*,
  arXiv:2506.10951 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

/-- A proper filter on a preorder `L` with bottom `⊥`, i.e., an `Order.PFilter L` avoiding `⊥`. -/
structure ProperPFilter (L : Type*) [Preorder L] [OrderBot L] where
  /-- Underlying `Order.PFilter L`. -/
  toPFilter : Order.PFilter L
  /-- Properness guard: `⊥` is not in the filter. -/
  bot_notMem' : (⊥ : L) ∉ toPFilter

namespace ProperPFilter

section Preorder

variable {L : Type*} [Preorder L] [OrderBot L]

/-- Membership view of `ProperPFilter L` as a subset of `L`. -/
instance instSetLike : SetLike (ProperPFilter L) L where
  coe F := F.toPFilter
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by congr; exact SetLike.coe_injective h

/-- Inclusion order on `ProperPFilter L` inherited from `SetLike`. -/
instance instPartialOrder : PartialOrder (ProperPFilter L) := .ofSetLike (ProperPFilter L)

/-- Two proper filters are equal iff they have the same elements. -/
@[ext] lemma ext {F G : ProperPFilter L} (h : ∀ x : L, x ∈ F ↔ x ∈ G) : F = G := SetLike.ext h

/-- Underlying set coercion of `F.toPFilter` equals that of `F`. -/
@[simp] lemma coe_toPFilter (F : ProperPFilter L) : (F.toPFilter : Set L) = F := rfl

/-- Membership in `F.toPFilter` coincides with membership in `F`. -/
@[simp] lemma mem_toPFilter {F : ProperPFilter L} {a : L} : a ∈ F.toPFilter ↔ a ∈ F := Iff.rfl

/-- Injectivity of `toPFilter : ProperPFilter L → Order.PFilter L`. -/
lemma toPFilter_injective :
    Function.Injective (toPFilter : ProperPFilter L → Order.PFilter L) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

/-- Order comparison on `toPFilter` coincides with order on `ProperPFilter L`. -/
@[simp] lemma toPFilter_le_iff {F G : ProperPFilter L} :
    F.toPFilter ≤ G.toPFilter ↔ F ≤ G := Iff.rfl

/-- `⊥` never belongs to a `ProperPFilter L`. -/
@[simp] lemma bot_notMem (F : ProperPFilter L) : (⊥ : L) ∉ F := F.bot_notMem'

/-- The underlying `Order.PFilter L` of a `ProperPFilter L` is proper. -/
lemma isProper_toPFilter (F : ProperPFilter L) : F.toPFilter.IsProper :=
  Order.PFilter.isProper_iff_bot_notMem.mpr F.bot_notMem'

/-- Upward closure of a `ProperPFilter L`. -/
lemma mem_of_le {F : ProperPFilter L} {x y : L} (h : x ≤ y) (hx : x ∈ F) : y ∈ F :=
  F.toPFilter.mem_of_le h hx

/-- Every `ProperPFilter L` is nonempty. -/
protected lemma nonempty (F : ProperPFilter L) : (F : Set L).Nonempty := F.toPFilter.nonempty

/-- Every `ProperPFilter L` is downward directed. -/
lemma directed (F : ProperPFilter L) : DirectedOn (· ≥ ·) (F : Set L) := F.toPFilter.directed

/-- Membership lifts along filter inclusion `F ≤ G`. -/
lemma mem_of_mem_of_le {F G : ProperPFilter L} {x : L} (hx : x ∈ F) (hFG : F ≤ G) : x ∈ G :=
  hFG hx

/-- Construct a `ProperPFilter L` from an `Order.PFilter L` satisfying `F.IsProper`. -/
def ofPFilter (F : Order.PFilter L) (hF : F.IsProper) : ProperPFilter L where
  toPFilter := F
  bot_notMem' := Order.PFilter.isProper_iff_bot_notMem.mp hF

/-- Membership in `ofPFilter F hF` coincides with membership in `F`. -/
@[simp, grind =] lemma mem_ofPFilter (F : Order.PFilter L) (hF : F.IsProper) (a : L) :
    a ∈ ofPFilter F hF ↔ a ∈ F := Iff.rfl

/-- Underlying set coercion of `ofPFilter F hF`. -/
@[simp] lemma coe_ofPFilter (F : Order.PFilter L) (hF : F.IsProper) :
    (ofPFilter F hF : Set L) = F := rfl

/-- `toPFilter` of `ofPFilter F hF` is `F`. -/
@[simp] lemma toPFilter_ofPFilter (F : Order.PFilter L) (hF : F.IsProper) :
    (ofPFilter F hF).toPFilter = F := rfl

/-- A `ProperPFilter L` is maximal if it admits no strictly finer proper filter. -/
def IsMaximal (F : ProperPFilter L) : Prop := ∀ G : ProperPFilter L, F ≤ G → F = G

/-- Unfolding characterization of `ProperPFilter.IsMaximal`. -/
lemma isMaximal_iff (F : ProperPFilter L) :
    F.IsMaximal ↔ ∀ G : ProperPFilter L, F ≤ G → F = G := Iff.rfl

/-- Zorn's lemma for proper filters: every `ProperPFilter L` extends to a maximal one. -/
theorem exists_le_isMaximal (F : ProperPFilter L) :
    ∃ U : ProperPFilter L, F ≤ U ∧ U.IsMaximal := by
  have hproper : F.toPFilter.dual.IsProper :=
    Order.PFilter.isProper_dual_iff.mpr F.isProper_toPFilter
  obtain ⟨J, hFJ, hJ⟩ := Order.Ideal.IsProper.exists_le_maximal hproper
  let U0 : Order.PFilter L := Order.Ideal.dualPFilterOrderIso L J
  let U : ProperPFilter L := ofPFilter U0 (Order.PFilter.isProper_dual_iff.mp hJ.toIsProper)
  refine ⟨U, fun x hx ↦ hFJ hx, fun G hUG ↦ ?_⟩
  by_contra hne
  have hlt : J < G.toPFilter.dual := by
    refine lt_of_le_of_ne (fun x hx ↦ hUG hx) fun heq ↦ hne (ext fun x ↦ ?_)
    have hmem : OrderDual.toDual x ∈ J ↔ OrderDual.toDual x ∈ G.toPFilter.dual := by rw [heq]
    exact hmem
  have hG_proper : G.toPFilter.dual.IsProper :=
    Order.PFilter.isProper_dual_iff.mpr G.isProper_toPFilter
  exact hG_proper.ne_univ (hJ.maximal_proper hlt)

end Preorder

section OrderTop

variable {L : Type*} [Preorder L] [OrderBot L] [OrderTop L]

/-- Every proper filter on a preorder with top contains `⊤`. -/
@[simp] lemma top_mem (F : ProperPFilter L) : (⊤ : L) ∈ F := F.toPFilter.top_mem

end OrderTop

section Principal

variable {L : Type*} [PartialOrder L] [OrderBot L]

/-- Principal proper filter `[a)` generated by a nonzero element `a ≠ ⊥`. -/
def principal (a : L) (ha : a ≠ ⊥) : ProperPFilter L where
  toPFilter := Order.PFilter.principal a
  bot_notMem' h := ha (le_bot_iff.mp (Order.PFilter.mem_principal.mp h))

/-- Membership characterization for `ProperPFilter.principal`. -/
@[simp, grind =] lemma mem_principal {a : L} {ha : a ≠ ⊥} {x : L} :
    x ∈ principal a ha ↔ a ≤ x := Iff.rfl

/-- Order comparison from a principal proper filter `principal a ha ≤ F`. -/
@[simp] lemma principal_le_iff {a : L} {ha : a ≠ ⊥} {F : ProperPFilter L} :
    principal a ha ≤ F ↔ a ∈ F := Order.PFilter.principal_le_iff

/-- Comparison between principal proper filters reverses the generator order. -/
lemma principal_le_principal_iff {a b : L} {ha : a ≠ ⊥} {hb : b ≠ ⊥} :
    principal a ha ≤ principal b hb ↔ b ≤ a := by simp

end Principal

section SemilatticeInf

variable {L : Type*} [SemilatticeInf L] [OrderBot L]

/-- Meet closure of a `ProperPFilter L`. -/
lemma inf_mem {F : ProperPFilter L} {x y : L} (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
  F.toPFilter.inf_mem hx hy

/-- Equivalence between `x ⊓ y ∈ F` and `x ∈ F ∧ y ∈ F` for a `ProperPFilter L`. -/
@[simp] lemma inf_mem_iff {F : ProperPFilter L} {x y : L} : x ⊓ y ∈ F ↔ x ∈ F ∧ y ∈ F :=
  Order.PFilter.inf_mem_iff

/-- Every element of a `ProperPFilter L` is distinct from `⊥`. -/
lemma ne_bot_of_mem {F : ProperPFilter L} {x : L} (hx : x ∈ F) : x ≠ ⊥ :=
  fun h ↦ F.bot_notMem (h ▸ hx)

/-- A proper filter `F` meshes with a subset `S : Set L` if `a ⊓ b ≠ ⊥` for all `a ∈ F`,
`b ∈ S`. -/
def MeshSet (F : ProperPFilter L) (S : Set L) : Prop := ∀ a ∈ F, ∀ b ∈ S, a ⊓ b ≠ ⊥

/-- Unfolding characterization of `ProperPFilter.MeshSet`. -/
lemma meshSet_def (F : ProperPFilter L) (S : Set L) :
    F.MeshSet S ↔ ∀ a ∈ F, ∀ b ∈ S, a ⊓ b ≠ ⊥ := Iff.rfl

/-- Two proper filters `F` and `G` mesh if `a ⊓ b ≠ ⊥` for all `a ∈ F` and `b ∈ G`. -/
def Mesh (F G : ProperPFilter L) : Prop := F.MeshSet (G : Set L)

/-- Unfolding characterization of `ProperPFilter.Mesh`. -/
lemma mesh_def (F G : ProperPFilter L) :
    F.Mesh G ↔ ∀ a ∈ F, ∀ b ∈ G, a ⊓ b ≠ ⊥ := Iff.rfl

/-- Symmetry of the meshing relation `ProperPFilter.Mesh`. -/
lemma Mesh_comm (F G : ProperPFilter L) : F.Mesh G ↔ G.Mesh F := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · rw [inf_comm]; exact h b hb a ha
  · rw [inf_comm]; exact h b hb a ha

/-- Any two ordered proper filters `F ≤ G` mesh. -/
lemma Mesh_of_le {F G : ProperPFilter L} (h : F ≤ G) : F.Mesh G :=
  fun _ ha _ hb ↦ G.ne_bot_of_mem (G.inf_mem (h ha) hb)

/-- Antitonicity of `MeshSet` in both the filter and the target set. -/
lemma MeshSet.mono {F G : ProperPFilter L} {S T : Set L}
    (hFG : F ≤ G) (hTS : T ⊆ S) (hG : G.MeshSet S) : F.MeshSet T :=
  fun a ha b hb ↦ hG a (hFG ha) b (hTS hb)

/-- Antitonicity of `Mesh` in both arguments. -/
lemma Mesh.mono {F F' G G' : ProperPFilter L}
    (hF : F ≤ F') (hG : G ≤ G') (h : F'.Mesh G') : F.Mesh G :=
  MeshSet.mono hF hG h

/-- Common upper bound filter generated by two meshing proper filters `F` and `G`. -/
def supOfMesh {F G : ProperPFilter L} (h : F.Mesh G) : ProperPFilter L where
  toPFilter :=
    { dual :=
        { carrier := {x : Lᵒᵈ | ∃ a ∈ F, ∃ b ∈ G, a ⊓ b ≤ OrderDual.ofDual x}
          lower' := fun _ _ hxy ⟨a, ha, b, hb, hax⟩ ↦ ⟨a, ha, b, hb, hax.trans hxy⟩
          nonempty' :=
            let ⟨a, ha⟩ := F.nonempty
            let ⟨b, hb⟩ := G.nonempty
            ⟨OrderDual.toDual (a ⊓ b), a, ha, b, hb, le_rfl⟩
          directed' := fun _ ⟨a₁, ha₁, b₁, hb₁, h₁⟩ _ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ ↦
            ⟨OrderDual.toDual ((a₁ ⊓ a₂) ⊓ (b₁ ⊓ b₂)),
              ⟨a₁ ⊓ a₂, F.inf_mem ha₁ ha₂, b₁ ⊓ b₂, G.inf_mem hb₁ hb₂, le_rfl⟩,
              (inf_le_inf inf_le_left inf_le_left).trans h₁,
              (inf_le_inf inf_le_right inf_le_right).trans h₂⟩ } }
  bot_notMem' := fun ⟨a, ha, b, hb, hbot⟩ ↦ h a ha b hb (le_bot_iff.mp hbot)

/-- Membership characterization for `ProperPFilter.supOfMesh`. -/
@[simp, grind =] lemma mem_supOfMesh_iff {F G : ProperPFilter L} (h : F.Mesh G) {x : L} :
    x ∈ supOfMesh h ↔ ∃ a ∈ F, ∃ b ∈ G, a ⊓ b ≤ x := Iff.rfl

/-- `F` is contained in `supOfMesh h`. -/
lemma le_supOfMesh_left {F G : ProperPFilter L} (h : F.Mesh G) : F ≤ supOfMesh h :=
  fun a ha ↦ let ⟨b, hb⟩ := G.nonempty; ⟨a, ha, b, hb, inf_le_left⟩

/-- `G` is contained in `supOfMesh h`. -/
lemma le_supOfMesh_right {F G : ProperPFilter L} (h : F.Mesh G) : G ≤ supOfMesh h :=
  fun b hb ↦ let ⟨a, ha⟩ := F.nonempty; ⟨a, ha, b, hb, inf_le_right⟩

/-- `supOfMesh h` is the least common upper bound of `F` and `G`. -/
lemma supOfMesh_le {F G H : ProperPFilter L} (h : F.Mesh G) (hFH : F ≤ H) (hGH : G ≤ H) :
    supOfMesh h ≤ H :=
  fun _ ⟨_, ha, _, hb, hle⟩ ↦ H.mem_of_le hle (H.inf_mem (hFH ha) (hGH hb))

/-- Any filter meshing with a maximal proper filter is contained in it. -/
lemma IsMaximal.le_of_mesh {U G : ProperPFilter L} (hU : U.IsMaximal) (h : U.Mesh G) :
    G ≤ U := by
  have heq : U = supOfMesh h := hU (supOfMesh h) (le_supOfMesh_left h)
  rw [heq]
  exact le_supOfMesh_right h

end SemilatticeInf

section SInf

variable {L : Type*} [SemilatticeInf L] [OrderBot L] [OrderTop L]

/-- Intersection of a nonempty family `D : Set (ProperPFilter L)` of proper filters on a meet
semilattice with `⊥` and `⊤` (where `⊤` guarantees nonemptiness and `hD` guarantees properness). -/
def sInfOfNonempty (D : Set (ProperPFilter L)) (hD : D.Nonempty) : ProperPFilter L where
  toPFilter :=
    { dual :=
        { carrier := {x : Lᵒᵈ | ∀ F ∈ D, OrderDual.ofDual x ∈ F}
          lower' := fun _ _ hxy hx F hFD ↦ F.mem_of_le hxy (hx F hFD)
          nonempty' := ⟨OrderDual.toDual ⊤, fun F _ ↦ F.top_mem⟩
          directed' := fun _ ha _ hb ↦
            ⟨OrderDual.toDual (_ ⊓ _), fun F hFD ↦ F.inf_mem (ha F hFD) (hb F hFD),
              inf_le_left, inf_le_right⟩ } }
  bot_notMem' h := let ⟨F₀, hF₀⟩ := hD; F₀.bot_notMem (h F₀ hF₀)

/-- Membership characterization for `ProperPFilter.sInfOfNonempty`. -/
@[simp, grind =] lemma mem_sInfOfNonempty_iff {D : Set (ProperPFilter L)} (hD : D.Nonempty)
    {x : L} : x ∈ sInfOfNonempty D hD ↔ ∀ F ∈ D, x ∈ F := Iff.rfl

/-- `sInfOfNonempty D hD` is contained in every member `F ∈ D`. -/
lemma sInfOfNonempty_le {D : Set (ProperPFilter L)} (hD : D.Nonempty) {F : ProperPFilter L}
    (hFD : F ∈ D) : sInfOfNonempty D hD ≤ F := fun _ hx ↦ hx F hFD

/-- `sInfOfNonempty D hD` is the greatest lower bound of `D` in `ProperPFilter L`. -/
lemma le_sInfOfNonempty {D : Set (ProperPFilter L)} (hD : D.Nonempty) {G : ProperPFilter L}
    (hGD : ∀ F ∈ D, G ≤ F) : G ≤ sInfOfNonempty D hD := fun _ hx F hFD ↦ hGD F hFD hx

end SInf

section Frame

variable {L : Type*} [Order.Frame L]

/-- Double-negation regular filter `F** = {x : L | ∃ m ∈ F, mᶜᶜ ≤ x}` of `F`. -/
def doubleStar (F : ProperPFilter L) : ProperPFilter L where
  toPFilter :=
    { dual :=
        { carrier := {x : Lᵒᵈ | ∃ m ∈ F, mᶜᶜ ≤ OrderDual.ofDual x}
          lower' := fun _ _ hxy ⟨m, hm, hmx⟩ ↦ ⟨m, hm, hmx.trans hxy⟩
          nonempty' := let ⟨m, hm⟩ := F.nonempty; ⟨OrderDual.toDual mᶜᶜ, m, hm, le_rfl⟩
          directed' := fun _ ⟨m₁, hm₁, h₁⟩ _ ⟨m₂, hm₂, h₂⟩ ↦
            ⟨OrderDual.toDual (m₁ ⊓ m₂)ᶜᶜ, ⟨m₁ ⊓ m₂, F.inf_mem hm₁ hm₂, le_rfl⟩,
              by change (m₁ ⊓ m₂)ᶜᶜ ≤ _; rw [compl_compl_inf_distrib]; exact inf_le_left.trans h₁,
              by
                change (m₁ ⊓ m₂)ᶜᶜ ≤ _
                rw [compl_compl_inf_distrib]
                exact inf_le_right.trans h₂⟩ } }
  bot_notMem' := fun ⟨_, hm, hmbot⟩ ↦
    F.ne_bot_of_mem hm (le_bot_iff.mp (le_compl_compl.trans hmbot))

/-- Definitional unfolding of `ProperPFilter.doubleStar`. -/
lemma doubleStar_def (F : ProperPFilter L) :
    (F.doubleStar : Set L) = {x : L | ∃ m ∈ F, mᶜᶜ ≤ x} := rfl

/-- Membership characterization for `ProperPFilter.doubleStar`. -/
@[simp, grind =] lemma mem_doubleStar_iff {F : ProperPFilter L} {x : L} :
    x ∈ F.doubleStar ↔ ∃ m ∈ F, mᶜᶜ ≤ x := Iff.rfl

/-- `F.doubleStar` is always coarser than `F` (`F.doubleStar ≤ F`). -/
lemma doubleStar_le (F : ProperPFilter L) : F.doubleStar ≤ F :=
  fun _ ⟨_, hm, hmx⟩ ↦ F.mem_of_le (le_compl_compl.trans hmx) hm

/-- Monotonicity of `ProperPFilter.doubleStar`. -/
lemma doubleStar_mono {F G : ProperPFilter L} (h : F ≤ G) : F.doubleStar ≤ G.doubleStar :=
  fun _ ⟨m, hm, hmx⟩ ↦ ⟨m, h hm, hmx⟩

/-- Idempotence of `ProperPFilter.doubleStar`. -/
@[simp] lemma doubleStar_idem (F : ProperPFilter L) : F.doubleStar.doubleStar = F.doubleStar := by
  refine le_antisymm (doubleStar_le F.doubleStar) fun _ ⟨m, hm, hmx⟩ ↦ ?_
  exact ⟨mᶜᶜ, ⟨m, hm, le_rfl⟩, by rw [compl_compl_compl]; exact hmx⟩

/-- Double complement of a nonzero frame element is nonzero. -/
lemma compl_compl_ne_bot {a : L} (ha : a ≠ ⊥) : aᶜᶜ ≠ ⊥ :=
  fun h ↦ ha (le_bot_iff.mp (le_compl_compl.trans h.le))

/-- The double-negation filter of a principal filter is generated by `aᶜᶜ`. -/
lemma doubleStar_principal (a : L) (ha : a ≠ ⊥) :
    (principal a ha).doubleStar = principal aᶜᶜ (compl_compl_ne_bot ha) := by
  ext x
  simp only [mem_doubleStar_iff, mem_principal]
  exact ⟨fun ⟨_, ham, hmx⟩ ↦ (compl_le_compl (compl_le_compl ham)).trans hmx,
    fun hax ↦ ⟨a, le_rfl, hax⟩⟩

/-- Preimage of a proper filter along a frame homomorphism `φ : FrameHom L L'`. -/
def comap {L' : Type*} [Order.Frame L'] (φ : FrameHom L L') (F : ProperPFilter L') :
    ProperPFilter L where
  toPFilter :=
    { dual :=
        { carrier := {x : Lᵒᵈ | φ (OrderDual.ofDual x) ∈ F}
          lower' := fun _ _ h hx ↦ F.mem_of_le (OrderHomClass.mono φ h) hx
          nonempty' := ⟨OrderDual.toDual ⊤, by simp⟩
          directed' := fun a ha b hb ↦
            ⟨OrderDual.toDual (OrderDual.ofDual a ⊓ OrderDual.ofDual b), by
              change φ (OrderDual.ofDual a ⊓ OrderDual.ofDual b) ∈ F
              rw [InfHomClass.map_inf]
              exact F.inf_mem ha hb, le_sup_left, le_sup_right⟩ } }
  bot_notMem' h := by
    change φ ⊥ ∈ F at h
    rw [map_bot] at h
    exact F.bot_notMem h

/-- Membership characterization for `ProperPFilter.comap`. -/
@[simp, grind =] lemma mem_comap_iff {L' : Type*} [Order.Frame L'] (φ : FrameHom L L')
    (F : ProperPFilter L') (x : L) : x ∈ F.comap φ ↔ φ x ∈ F := Iff.rfl

/-- Monotonicity of `ProperPFilter.comap`. -/
lemma comap_mono {L' : Type*} [Order.Frame L'] (φ : FrameHom L L')
    {F G : ProperPFilter L'} (h : F ≤ G) : F.comap φ ≤ G.comap φ := fun _ hx ↦ h hx

/-- `comap` along the identity frame homomorphism is the identity. -/
@[simp] lemma comap_id (F : ProperPFilter L) : F.comap (FrameHom.id L) = F := ext fun _ ↦ Iff.rfl

/-- `comap` is contravariantly functorial in `FrameHom`. -/
lemma comap_comp {L' L'' : Type*} [Order.Frame L'] [Order.Frame L'']
    (φ : FrameHom L L') (ψ : FrameHom L' L'') (F : ProperPFilter L'') :
    F.comap (ψ.comp φ) = (F.comap ψ).comap φ := ext fun _ ↦ Iff.rfl

/-- The proper filter `{l : L | φ l}` associated to a locale point `φ : Locale.PT L`. -/
def ofFrameHom (φ : Locale.PT L) : ProperPFilter L where
  toPFilter :=
    { dual :=
        { carrier := {l : Lᵒᵈ | φ (OrderDual.ofDual l)}
          lower' := fun _ _ h ha ↦ by
            have hle : φ _ → φ _ := OrderHomClass.mono φ h
            exact hle ha
          nonempty' := ⟨OrderDual.toDual ⊤, by simp⟩
          directed' := fun a ha b hb ↦
            ⟨OrderDual.toDual (OrderDual.ofDual a ⊓ OrderDual.ofDual b), by
              change φ (OrderDual.ofDual a ⊓ OrderDual.ofDual b)
              rw [InfHomClass.map_inf]
              exact ⟨ha, hb⟩, le_sup_left, le_sup_right⟩ } }
  bot_notMem' h := by
    change φ ⊥ at h
    rw [map_bot] at h
    exact h

/-- Membership characterization for `ProperPFilter.ofFrameHom`. -/
@[simp, grind =] lemma mem_ofFrameHom_iff (φ : Locale.PT L) (l : L) :
    l ∈ ofFrameHom φ ↔ φ l := Iff.rfl

/-- `ofFrameHom` pulls back along frame homomorphisms via `comap`. -/
lemma ofFrameHom_comp {L' : Type*} [Order.Frame L'] (ψ : Locale.PT L') (φ : FrameHom L L') :
    ofFrameHom (ψ.comp φ) = (ofFrameHom ψ).comap φ := ext fun _ ↦ Iff.rfl

end Frame

section SetBridge

variable {X : Type*}

/-- Convert a `ProperPFilter (Set X)` to a `Filter X`. -/
def toFilter (F : ProperPFilter (Set X)) : Filter X where
  sets := (F : Set (Set X))
  univ_sets := F.top_mem
  sets_of_superset hx hxy := F.mem_of_le hxy hx
  inter_sets hx hy := F.inf_mem hx hy

/-- Every `F.toFilter` is `Filter.NeBot`. -/
lemma toFilter_neBot (F : ProperPFilter (Set X)) : F.toFilter.NeBot :=
  Filter.neBot_iff.mpr fun h ↦ F.bot_notMem (by change (∅ : Set X) ∈ F.toFilter; rw [h]; trivial)

/-- Properness (`NeBot`) of `F.toFilter`. -/
instance instNeBotToFilter (F : ProperPFilter (Set X)) : F.toFilter.NeBot := F.toFilter_neBot

/-- Convert a `NeBot` `Filter X` to a `ProperPFilter (Set X)`. -/
def ofFilter (F : Filter X) [F.NeBot] : ProperPFilter (Set X) where
  toPFilter :=
    { dual :=
        { carrier := {s : (Set X)ᵒᵈ | OrderDual.ofDual s ∈ F}
          lower' := fun _ _ h ha ↦ Filter.mem_of_superset ha h
          nonempty' := ⟨OrderDual.toDual Set.univ, Filter.univ_mem⟩
          directed' := fun _ ha _ hb ↦
            ⟨OrderDual.toDual (_ ∩ _), Filter.inter_mem ha hb, le_sup_left, le_sup_right⟩ } }
  bot_notMem' h := ‹F.NeBot›.ne (Filter.empty_mem_iff_bot.mp h)

/-- Membership characterization for `ProperPFilter.toFilter`. -/
@[simp, grind =] lemma mem_toFilter_iff {F : ProperPFilter (Set X)} {s : Set X} :
    s ∈ F.toFilter ↔ s ∈ F := Iff.rfl

/-- Membership characterization for `ProperPFilter.ofFilter`. -/
@[simp, grind =] lemma mem_ofFilter_iff {F : Filter X} [F.NeBot] {s : Set X} :
    s ∈ ofFilter F ↔ s ∈ F := Iff.rfl

/-- `toFilter` is left inverse to `ofFilter`. -/
@[simp] lemma toFilter_ofFilter (F : Filter X) [F.NeBot] : (ofFilter F).toFilter = F :=
  Filter.ext fun _ ↦ Iff.rfl

/-- `ofFilter` is left inverse to `toFilter`. -/
@[simp] lemma ofFilter_toFilter (F : ProperPFilter (Set X)) : ofFilter F.toFilter = F :=
  ext fun _ ↦ Iff.rfl

/-- `toFilter` reverses order: `F ≤ G ↔ G.toFilter ≤ F.toFilter`. -/
lemma toFilter_le_iff {F G : ProperPFilter (Set X)} : F ≤ G ↔ G.toFilter ≤ F.toFilter := Iff.rfl

/-- `ofFilter` reverses order: `F ≤ G ↔ ofFilter G ≤ ofFilter F`. -/
lemma ofFilter_le_iff {F G : Filter X} [F.NeBot] [G.NeBot] :
    F ≤ G ↔ ofFilter G ≤ ofFilter F := Iff.rfl

/-- A nonempty supremum of `NeBot` filters is `NeBot`. -/
lemma sSup_neBot {D : Set (Filter X)} (hD : D.Nonempty) (hNe : ∀ F ∈ D, F.NeBot) :
    (sSup D).NeBot := by
  refine Filter.neBot_iff.mpr fun h ↦ ?_
  obtain ⟨F, hFD⟩ := hD
  have hempty : (∅ : Set X) ∈ sSup D := by rw [h]; trivial
  exact (hNe F hFD).ne (Filter.empty_mem_iff_bot.mp (Filter.mem_sSup.mp hempty F hFD))

/-- `toFilter` sends `sInfOfNonempty` to the `Filter` supremum `sSup`. -/
lemma toFilter_sInfOfNonempty (D : Set (ProperPFilter (Set X))) (hD : D.Nonempty) :
    (sInfOfNonempty D hD).toFilter = sSup (toFilter '' D) := by
  ext s
  simp only [mem_toFilter_iff, mem_sInfOfNonempty_iff, Filter.mem_sSup, Set.forall_mem_image]

/-- `ofFilter` sends a nonempty supremum `sSup D` of `NeBot` filters to `sInfOfNonempty`. -/
lemma ofFilter_sSup {D : Set (Filter X)} (hD : D.Nonempty) (hNe : ∀ F ∈ D, F.NeBot)
    (hs : (sSup D).NeBot := sSup_neBot hD hNe) :
    @ofFilter X (sSup D) hs =
      sInfOfNonempty {G : ProperPFilter (Set X) | G.toFilter ∈ D}
        (let ⟨F, hF⟩ := hD; let _ := hNe F hF; ⟨ofFilter F, by simpa using hF⟩) := by
  ext s
  simp only [mem_ofFilter_iff, Filter.mem_sSup, mem_sInfOfNonempty_iff, Set.mem_ofPred_eq]
  refine ⟨fun h G hGD ↦ h G.toFilter hGD, fun h F hFD ↦ ?_⟩
  let _ := hNe F hFD
  exact h (ofFilter F) (by simpa using hFD)

end SetBridge

end ProperPFilter

end Order
