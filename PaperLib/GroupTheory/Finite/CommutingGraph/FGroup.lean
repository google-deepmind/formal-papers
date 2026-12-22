module

public import PaperLib.GroupTheory.Finite.CommutingGraph.Basic

/-!
# $F$-Groups (Itô–Rebmann Groups with Flat Proper Element Centralizers)

Following Itô (*Nagoya Math. J.* **6** (1953), 17–28) and Rebmann (*Arch. Math. (Basel)* **22**
(1971), 225–230), a group $G$ is an **$F$-group** (`PaperLib.Group.IsFGroup G`) if no proper element
centralizer strictly contains another: for all non-central elements $x, y \in G \setminus Z(G)$,
the inclusion $C_G(x) \le C_G(y)$ implies $C_G(x) = C_G(y)$.

Every commutative group is vacuously an $F$-group, and every AC-group
(`PaperLib.Group.IsACGroup G`, in which all non-central element centralizers are commutative) is an
$F$-group. Unlike commutativity, the $F$-group property fails to be closed under direct products of
non-commutative groups: for instance, $S_3$ and $D_8$ (`DihedralGroup 4`) are non-commutative
$F$-groups whereas $D_8 \times D_8$ is not an $F$-group. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Group.IsFGroup`: predicate typeclass asserting that containment among centralizers of
  non-central elements forces equality.

## Main results

- `PaperLib.Group.isFGroup_iff`: explicit universal quantifier characterization of
  `PaperLib.Group.IsFGroup`.
- `PaperLib.Group.IsFGroup.of_isMulCommutative`: every commutative group is an $F$-group.
- `PaperLib.Group.IsACGroup.isFGroup`, `PaperLib.Group.IsACGroup.toIsFGroup`: every AC-group is an
  $F$-group.
- `PaperLib.MulEquiv.isFGroup_iff`: invariance of `PaperLib.Group.IsFGroup` under group
  isomorphisms.
- `PaperLib.Group.isFGroup_perm_fin_three`, `PaperLib.Group.isFGroup_dihedralGroup_four`,
  `PaperLib.Group.not_isFGroup_dihedralGroup_four_prod`: concrete positive and negative finite-group
  benchmarks.

## References

* N. Itô, *On finite groups with given conjugate types I*, Nagoya Math. J. **6** (1953), 17–28,
  `doi:10.1017/s0027763000016937`.
* J. Rebmann, *$F$-Gruppen*, Arch. Math. (Basel) **22** (1971), 225–230.
* B. Huppert, *Endliche Gruppen I*, Springer, 1967, `doi:10.1007/978-3-642-64981-3`.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, 2008, `doi:10.1090/gsm/092`.
* William Cocke, Mark L. Lewis, Ryan McCulloch, *A Möbius function on the centralizer lattice*,
  arXiv:2512.13839 (2025) (source licensed under CC BY 4.0).

## Tags

F-group, commuting graph, AC-group, centralizer, finite group
-/

public section

namespace PaperLib

namespace Group

section Basic

variable {G H : Type*} [Group G] [Group H]

variable (G) in
/-- A group `G` is an **$F$-group** (in the sense of Itô and Rebmann) if for all non-central
elements `x, y ∉ Subgroup.center G`, the containment
`Subgroup.centralizer {x} ≤ Subgroup.centralizer {y}` implies equality
`Subgroup.centralizer {x} = Subgroup.centralizer {y}`. -/
class IsFGroup : Prop where
  /-- Containment between centralizers of non-central elements forces equality. -/
  centralizer_eq_of_le :
    ∀ {x y : G}, x ∉ Subgroup.center G → y ∉ Subgroup.center G →
      Subgroup.centralizer ({x} : Set G) ≤ Subgroup.centralizer ({y} : Set G) →
      Subgroup.centralizer ({x} : Set G) = Subgroup.centralizer ({y} : Set G)

variable (G) in
/-- Explicit universal-quantifier characterization of `PaperLib.Group.IsFGroup`. -/
@[grind =]
theorem isFGroup_iff :
    IsFGroup G ↔
      ∀ x y : G, x ∉ Subgroup.center G → y ∉ Subgroup.center G →
        Subgroup.centralizer ({x} : Set G) ≤ Subgroup.centralizer ({y} : Set G) →
        Subgroup.centralizer ({x} : Set G) = Subgroup.centralizer ({y} : Set G) :=
  ⟨fun ⟨h⟩ _ _ ↦ h, fun h ↦ ⟨fun hx hy ↦ h _ _ hx hy⟩⟩

/-- Every commutative group is vacuously an $F$-group, since every element belongs to the center. -/
instance (priority := 100) IsFGroup.of_isMulCommutative [IsMulCommutative G] : IsFGroup G :=
  ⟨fun {x _} hx _ _ ↦
    (hx (Subgroup.mem_center_iff.mpr fun g ↦ ‹IsMulCommutative G›.is_comm.comm g x)).elim⟩

/-- Every AC-group (`PaperLib.Group.IsACGroup G`) is an $F$-group: if `C_G(x) ≤ C_G(y)` with `y`
non-central, then `x ∈ C_G(y)` commutes with every element of the commutative subgroup `C_G(y)`,
forcing `C_G(y) ≤ C_G(x)`. -/
theorem IsACGroup.isFGroup (hAC : IsACGroup G) : IsFGroup G := by
  refine ⟨fun {x y} _ hy hle ↦ le_antisymm hle fun z hz ↦ ?_⟩
  rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
  have hx_mem : x ∈ Subgroup.centralizer ({y} : Set G) :=
    hle (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have hcomm := hAC.centralizer_isMulCommutative y hy
  have hz_mem : z ∈ Subgroup.centralizer ({y} : Set G) :=
    Subgroup.mem_centralizer_singleton_iff.mpr hz
  exact congrArg Subtype.val (hcomm.is_comm.comm ⟨z, hz_mem⟩ ⟨x, hx_mem⟩)

/-- Typeclass inheritance from `PaperLib.Group.IsACGroup` to `PaperLib.Group.IsFGroup`. -/
instance (priority := 100) IsACGroup.toIsFGroup [IsACGroup G] : IsFGroup G :=
  IsACGroup.isFGroup ‹IsACGroup G›

private lemma map_centralizer_singleton_mulEquiv (e : G ≃* H) (x : G) :
    (Subgroup.centralizer ({x} : Set G)).map (e : G →* H) =
      Subgroup.centralizer ({e x} : Set H) := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz.map e
  · simpa using hy.map e.symm

private lemma isFGroup_of_mulEquiv (e : G ≃* H) [IsFGroup G] : IsFGroup H := by
  refine ⟨fun {x y} hx hy hle ↦ ?_⟩
  have hx' : e.symm x ∉ Subgroup.center G := fun hc ↦
    hx (Subgroup.mem_center_iff.mpr fun z ↦ by
      simpa only [map_mul, e.apply_symm_apply] using
        congrArg e (Subgroup.mem_center_iff.mp hc (e.symm z)))
  have hy' : e.symm y ∉ Subgroup.center G := fun hc ↦
    hy (Subgroup.mem_center_iff.mpr fun z ↦ by
      simpa only [map_mul, e.apply_symm_apply] using
        congrArg e (Subgroup.mem_center_iff.mp hc (e.symm z)))
  have hle' : Subgroup.centralizer ({e.symm x} : Set G) ≤
      Subgroup.centralizer ({e.symm y} : Set G) := by
    intro g hg
    have heg : e g ∈ Subgroup.centralizer ({x} : Set H) := by
      have hmap := map_centralizer_singleton_mulEquiv e (e.symm x)
      rw [e.apply_symm_apply] at hmap
      rw [← hmap]
      exact Subgroup.mem_map_of_mem (e : G →* H) hg
    have hey : e g ∈ Subgroup.centralizer ({y} : Set H) := hle heg
    rw [Subgroup.mem_centralizer_singleton_iff] at hey ⊢
    simpa using hey.map e.symm
  have heq := IsFGroup.centralizer_eq_of_le hx' hy' hle'
  have hmap := congrArg (Subgroup.map (e : G →* H)) heq
  rwa [map_centralizer_singleton_mulEquiv, map_centralizer_singleton_mulEquiv,
    e.apply_symm_apply, e.apply_symm_apply] at hmap

end Basic

end Group

namespace MulEquiv

/-- The $F$-group property `PaperLib.Group.IsFGroup` is preserved under group isomorphisms. -/
theorem isFGroup_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsFGroup G ↔ Group.IsFGroup H :=
  ⟨fun _ ↦ Group.isFGroup_of_mulEquiv e, fun _ ↦ Group.isFGroup_of_mulEquiv e.symm⟩

end MulEquiv

namespace Group

section Benchmarks

open DihedralGroup

/-- The symmetric group `Equiv.Perm (Fin 3)` ($S_3$) is a non-commutative $F$-group. -/
theorem isFGroup_perm_fin_three : IsFGroup (Equiv.Perm (Fin 3)) :=
  isACGroup_perm_fin_three.isFGroup

/-- The dihedral group `DihedralGroup 4` ($D_8$) of order $8$ is a non-commutative $F$-group. -/
theorem isFGroup_dihedralGroup_four : IsFGroup (DihedralGroup 4) :=
  isACGroup_dihedralGroup_four.isFGroup

/-- The direct product `DihedralGroup 4 × DihedralGroup 4` ($D_8 \times D_8$) is not an $F$-group:
the non-central elements `(r 1, sr 0)` and `(r 1, 1)` satisfy
`C((r 1, sr 0)) < C((r 1, 1))`. -/
theorem not_isFGroup_dihedralGroup_four_prod :
    ¬ IsFGroup (DihedralGroup 4 × DihedralGroup 4) := by
  intro hF
  have hx : ((r 1 : DihedralGroup 4), (1 : DihedralGroup 4)) ∉
      Subgroup.center (DihedralGroup 4 × DihedralGroup 4) := fun h ↦
    absurd (Prod.ext_iff.mp (Subgroup.mem_center_iff.mp h (sr 0, 1))).1 (by decide)
  have hy : ((r 1 : DihedralGroup 4), (sr 0 : DihedralGroup 4)) ∉
      Subgroup.center (DihedralGroup 4 × DihedralGroup 4) := fun h ↦
    absurd (Prod.ext_iff.mp (Subgroup.mem_center_iff.mp h (sr 0, 1))).1 (by decide)
  have hle :
      Subgroup.centralizer ({((r 1 : DihedralGroup 4), (sr 0 : DihedralGroup 4))} :
          Set (DihedralGroup 4 × DihedralGroup 4)) ≤
        Subgroup.centralizer ({((r 1 : DihedralGroup 4), (1 : DihedralGroup 4))} :
          Set (DihedralGroup 4 × DihedralGroup 4)) := by
    intro z hz
    have hz' := Prod.ext_iff.mp (Subgroup.mem_centralizer_singleton_iff.mp hz)
    exact Subgroup.mem_centralizer_singleton_iff.mpr (Prod.ext hz'.1 (by simp))
  have heq := hF.centralizer_eq_of_le hy hx hle
  have hmem : ((1 : DihedralGroup 4), (r 1 : DihedralGroup 4)) ∈
      Subgroup.centralizer ({((r 1 : DihedralGroup 4), (1 : DihedralGroup 4))} :
        Set (DihedralGroup 4 × DihedralGroup 4)) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (Prod.ext (by simp) (by simp))
  rw [← heq, Subgroup.mem_centralizer_singleton_iff] at hmem
  exact absurd (Prod.ext_iff.mp hmem).2 (by decide)

end Benchmarks

end Group

end PaperLib

end
