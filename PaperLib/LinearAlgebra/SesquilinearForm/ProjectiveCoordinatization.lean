module

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import PaperLib.Logic.NonClassical.Orthoset
public import PaperLib.Order.Lattice.AtomisticModular

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import PaperLib.Order.Lattice.Semimodular.ModularEquivalence

/-!
# Synthetic Projective Geometry and Coordinatization of AC Orthomodular Lattices

Establishes projective coordinatization for complete, product-irreducible, atomistic orthomodular
lattices with the covering property (AC) of height at least `4`: bilateral semimodularity and
complement covering reversal, irreducibility of the synthetic projective geometry on atoms,
Spatial Desargues on the affine complement of a coatom hyperplane, and line-isomorphism of the atom
space with `Projectivization Kᵐᵒᵖ H` over the trace-endomorphism division ring `K` (`4 ≤ rank`).

## Main results

- `PaperLib.OrthomodularSpace.isUpperModularLattice_of_isACLattice`
- `PaperLib.OrthomodularSpace.covBy_compl_iff`
- `PaperLib.OrthomodularSpace.isLowerModularLattice_of_oml_isACLattice`
- `PaperLib.OrthomodularSpace.atomProjectiveGeometry`
- `PaperLib.OrthomodularSpace.isIrreducible_atomProjectiveGeometry`
- `PaperLib.OrthomodularSpace.exists_projective_coordinatization`

## References

- C. Piron, *Axiomatique quantique*, Helv. Phys. Acta **37** (1964), 439–468,
  DOI `10.5169/seals-113494`.
- E. Artin, *Geometric Algebra*, Interscience Publishers, New York, 1957, Chapter II.
- F. Maeda and S. Maeda, *Theory of Symmetric Lattices*, Springer-Verlag, 1970, Theorem 34.2,
  DOI `10.1007/978-3-642-46248-1`.
* Bert Lindenhovius, Thomas Vetterlein, *A characterisation of orthomodular spaces by Sasaki
  maps*, arXiv:2207.09148 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.OrthomodularSpace
open MulOpposite ComplOrthomodularLattice

/-! ### 1. Bilateral Semimodularity and Finite-Join Modular Intervals -/

/-- Every bounded AC lattice is upper semimodular (`IsUpperModularLattice`). -/
theorem isUpperModularLattice_of_isACLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [Order.IsACLattice L] : IsUpperModularLattice L where
  covBy_sup_of_inf_covBy {x y} hcov := by
    have ⟨a, ha, hax, haxy⟩ : ∃ a : L, IsAtom a ∧ a ≤ x ∧ ¬ a ≤ x ⊓ y := (by
      by_contra! hall; exact hcov.lt.not_ge (le_iff_atom_le_imp.mpr fun a ha hax ↦ hall a ha hax));
      have hay : ¬ a ≤ y := fun h ↦ haxy (le_inf hax h); have hx_eq : x = x ⊓ y ⊔ a :=
      ((hcov.eq_or_eq le_sup_left (sup_le inf_le_left hax)).resolve_left fun h ↦ haxy (h ▸
      le_sup_right)).symm; have hsup : x ⊔ y = y ⊔ a :=
      (by rw [hx_eq, sup_right_comm, sup_eq_right.mpr (inf_le_right : x ⊓ y ≤ y)]); rw [hsup]; exact
      Order.HasCoveringProperty.covBy_sup_of_isAtom_not_le ha hay
private lemma sup_inf_compl {L : Type*} [Order.CompleteOrthomodularLattice L] {u q : L}
    (hq : q ≤ uᶜ) : (u ⊔ q) ⊓ uᶜ = q := by
  have h := orthomodular (Ortholattice.le_compl_iff_le_compl.mpr hq)
  simpa only [Ortholattice.compl_compl, Ortholattice.compl_sup, Ortholattice.compl_inf, sup_comm,
    inf_comm] using (congrArg Compl.compl h).symm
private lemma covBy_compl_of_covBy {L : Type*} [Order.CompleteOrthomodularLattice L] {u v : L}
    (h : u ⋖ v) : vᶜ ⋖ uᶜ :=
  have hlt {x y : L} (hxy : x < y) : yᶜ < xᶜ :=
    (Ortholattice.compl_anti hxy.le).lt_of_ne fun e ↦ hxy.ne (Ortholattice.compl_inj.mp e.symm)
  ⟨hlt h.lt, fun _ hvc hcu ↦ h.2 (Ortholattice.compl_compl u ▸ hlt hcu)
    (Ortholattice.compl_compl v ▸ hlt hvc)⟩

/-- In a complete orthomodular AC lattice, orthocomplementation reverses covering relations. -/
theorem covBy_compl_iff {L : Type*} [Order.CompleteOrthomodularLattice L] [Order.IsACLattice L]
    {u v : L} : u ⋖ v ↔ vᶜ ⋖ uᶜ :=
  ⟨covBy_compl_of_covBy,
    fun h ↦ by simpa only [Ortholattice.compl_compl] using covBy_compl_of_covBy h⟩

/-- Every complete orthomodular AC lattice is lower semimodular (`IsLowerModularLattice`). -/
theorem isLowerModularLattice_of_oml_isACLattice {L : Type*}
    [Order.CompleteOrthomodularLattice L] [Order.IsACLattice L] : IsLowerModularLattice L where
  inf_covBy_of_covBy_sup {x y} h := by
    let _ : IsUpperModularLattice L := isUpperModularLattice_of_isACLattice; rw [covBy_compl_iff,
      Ortholattice.compl_sup] at h; have hsup : yᶜ ⋖ xᶜ ⊔ yᶜ := covBy_sup_of_inf_covBy_left h;
      rwa [← Ortholattice.compl_inf, ← covBy_compl_iff] at hsup
section IntervalHelpers
open _root_.Order _root_.Order.Orthoset
open PaperLib.Order (rank rank_def coe_rank rank_strictMono rank_mono rank_bot
  covBy_iff_le_and_rank_eq_add_one)
open scoped Set.Icc
private local instance instUpperMod {L : Type*} [Lattice L] [BoundedOrder L] [IsACLattice L] :
  IsUpperModularLattice L := isUpperModularLattice_of_isACLattice
private local instance instLowerMod {L : Type*} [CompleteOrthomodularLattice L] [IsACLattice L] :
  IsLowerModularLattice L := isLowerModularLattice_of_oml_isACLattice
private abbrev Pts (L : Type*) [PartialOrder L] [OrderBot L] := AtomOrthoset L
section BoundedLattice
variable {L : Type*} [Lattice L] [BoundedOrder L]
private lemma atom_ne_iff_not_le {p q : Pts L} : p ≠ q ↔ ¬ p.val ≤ q.val := ⟨fun hne hle ↦ hne
  (AtomOrthoset.ext ((q.isAtom.le_iff_eq p.isAtom.1).mp hle)), fun hle hEq ↦ hle (hEq ▸ le_rfl)⟩
private lemma atom_icc_iff {e : L} [Fact ((⊥ : L) ≤ e)] (x : Set.Icc (⊥ : L) e) :
    IsAtom x ↔ IsAtom (x : L) :=
  ⟨fun ⟨hne, hlt⟩ ↦ ⟨fun hb ↦ hne (Subtype.ext hb), fun b hbx ↦ congrArg Subtype.val
    (hlt ⟨b, bot_le, hbx.le.trans x.property.2⟩ hbx)⟩, fun ⟨hne, hlt⟩ ↦
    ⟨fun hb ↦ hne (congrArg Subtype.val hb), fun y hyx ↦ Subtype.ext (hlt y.val hyx)⟩⟩
private lemma atomistic_icc [IsAtomistic L] (e : L) [Fact ((⊥ : L) ≤ e)] :
    IsAtomistic (Set.Icc (⊥ : L) e) where
  isLUB_atoms x := ⟨{y : Set.Icc (⊥ : L) e | IsAtom (y : L) ∧ y ≤ x},
    ⟨fun _ hy ↦ hy.2, fun _ hu ↦ (isLUB_atoms_le (x : L)).2 fun a ⟨ha, hax⟩ ↦
      hu (a := ⟨a, bot_le, hax.trans x.property.2⟩) ⟨ha, hax⟩⟩,
    fun y hy ↦ (atom_icc_iff y).mpr hy.1⟩
private lemma covBy_icc_iff {e : L} {x y : Set.Icc (⊥ : L) e} : x ⋖ y ↔ (x : L) ⋖ (y : L) := by
  have hord : (Set.range (OrderEmbedding.subtype (· ∈ Set.Icc (⊥ : L) e))).OrdConnected := by
    rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype]; exact Set.ordConnected_Icc
  exact (hord.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Icc (⊥ : L) e))).symm
private lemma height_icc_bot {e : L} (x : Set.Icc (⊥ : L) e) : height x = height (x : L) := by
  apply WithBot.coe_injective; rw [height_eq_krullDim_Iic, height_eq_krullDim_Iic]
  exact Order.krullDim_eq_of_orderIso ⟨⟨fun y ↦ ⟨y.val.val, y.property⟩,
    fun z ↦ ⟨⟨z.val, bot_le, z.property.trans x.property.2⟩, z.property⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
private lemma rank_icc_bot {e : L} (x : Set.Icc (⊥ : L) e) : rank x = rank (x : L) := by
  simp only [PaperLib.Order.rank_def, height_icc_bot]
private lemma finDim_icc {e : L} (he : height e < ⊤) :
    FiniteDimensionalOrder (Set.Icc (⊥ : L) e) := by
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨Order.krullDim_ne_bot_iff.mpr
    ⟨⟨⊥, le_rfl, bot_le⟩⟩, ?_⟩; rw [← Order.coe_intervalLength (bot_le : (⊥ : L) ≤ e),
    Order.intervalLength_bot_eq_height]; exact (WithBot.coe_lt_coe.mpr he).ne
private lemma coe_rk {e x : L} (he : height e < ⊤) (hxe : x ≤ e) : (rank x : ℕ∞) = height x := by
  let _ := finDim_icc he; let x' : Set.Icc (⊥ : L) e := ⟨x, bot_le, hxe⟩
  rw [← rank_icc_bot x', coe_rank x', height_icc_bot x']
private lemma rk_mono {e x y : L} (he : height e < ⊤) (hy : y ≤ e) (hxy : x ≤ y) :
    rank x ≤ rank y := let _ := finDim_icc he; by
  simpa only [rank_icc_bot] using
    rank_mono (show (⟨x, bot_le, hxy.trans hy⟩ : Set.Icc (⊥ : L) e) ≤ ⟨y, bot_le, hy⟩ from hxy)
private lemma rk_strictMono {e x y : L} (he : height e < ⊤) (hy : y ≤ e) (hxy : x < y) :
    rank x < rank y := let _ := finDim_icc he; by
  simpa only [rank_icc_bot] using
    rank_strictMono (show (⟨x, bot_le, hxy.le.trans hy⟩ : Set.Icc (⊥ : L) e) < ⟨y, bot_le, hy⟩ from
      hxy)
private lemma eq_of_le_rk_eq {e x y : L} (he : height e < ⊤) (hy : y ≤ e) (hxy : x ≤ y)
    (hr : rank x = rank y) : x = y :=
  by_contra fun hne ↦ (rk_strictMono he hy (lt_of_le_of_ne hxy hne)).ne hr
section BoundedAC
variable [IsACLattice L]
private lemma atom_covBy_sup {p q : Pts L} (hpq : p ≠ q) : p.val ⋖ p.val ⊔ q.val :=
  HasCoveringProperty.covBy_sup_of_isAtom_not_le q.isAtom (atom_ne_iff_not_le.mp hpq.symm)
private lemma sup_atom_eq {p q r : Pts L} (hpq : p ≠ q) (hpr : p ≠ r) (hr : r.val ≤ p.val ⊔ q.val) :
    p.val ⊔ r.val = p.val ⊔ q.val := ((atom_covBy_sup hpq).eq_or_eq (atom_covBy_sup hpr).lt.le
  (sup_le le_sup_left hr)).resolve_left (atom_covBy_sup hpr).lt.ne'
private lemma covSeries_sup {e : L} (s : RelSeries {(x, y) : L × L | x ⋖ y}) (h0 : s.head = ⊥)
    (hl : s.last = e) (a : Pts L) : ∃ t : RelSeries {(x, y) : L × L | x ⋖ y},
    t.head = ⊥ ∧ t.last = e ⊔ a.val ∧ t.length ≤ s.length + 1 := by
  by_cases ha : a.val ≤ e; · exact ⟨s, h0, by rw [sup_eq_left.mpr ha, hl], Nat.le_succ _⟩
  exact ⟨s.snoc (e ⊔ a.val) (by
    change s.last ⋖ _; rw [hl]; exact HasCoveringProperty.covBy_sup_of_isAtom_not_le a.isAtom ha),
    by simp [h0], by simp, by simp⟩
private lemma ht_le_cov {e : L} (s : RelSeries {(x, y) : L × L | x ⋖ y}) (h0 : s.head = ⊥)
    (hl : s.last = e) : height e ≤ s.length := by
  let _ : Fact ((⊥ : L) ≤ e) := ⟨bot_le⟩; let toLT : LTSeries L := s.map ⟨id, fun h ↦ h.lt⟩; let s'
    : RelSeries {(x, y) : Set.Icc (⊥ : L) e × Set.Icc (⊥ : L) e | x ⋖ y} := ⟨s.length, fun i ↦ ⟨s i,
    bot_le, (toLT.monotone (Fin.le_last i)).trans hl.le⟩, fun i ↦ covBy_icc_iff.mpr (s.step i)⟩
  have hkd := IsUpperModularLattice.krullDim_le_of_covBySeries s' (Subtype.ext h0) (Subtype.ext hl)
  rw [← Order.coe_intervalLength (bot_le : (⊥ : L) ≤ e), Order.intervalLength_bot_eq_height] at hkd
  exact WithBot.coe_le_coe.mp hkd
private lemma exists_covSeries_sup3 (a b c : Pts L) : ∃ s : RelSeries {(x, y) : L × L | x ⋖ y},
    s.head = ⊥ ∧ s.last = a.val ⊔ b.val ⊔ c.val ∧ s.length ≤ 3 := by
  let s0 : RelSeries {(x, y) : L × L | x ⋖ y} := RelSeries.singleton _ ⊥
  obtain ⟨s1, h10, h1l, h1len⟩ := covSeries_sup s0 rfl rfl a
  rw [show s0.last = ⊥ from rfl, bot_sup_eq] at h1l; rw [show s0.length = 0 from rfl] at h1len
  obtain ⟨s2, h20, h2l, h2len⟩ := covSeries_sup s1 h10 h1l b
  obtain ⟨s3, h30, h3l, h3len⟩ := covSeries_sup s2 h20 h2l c; exact ⟨s3, h30, h3l, by omega⟩
private lemma ht_sup3_le (a b c : Pts L) : height (a.val ⊔ b.val ⊔ c.val) ≤ 3 :=
  let ⟨s3, h30, h3l, h3len⟩ := exists_covSeries_sup3 a b c
  (ht_le_cov s3 h30 h3l).trans (by exact_mod_cast h3len)
private lemma ht_sup4_le (a b c d : Pts L) : height (a.val ⊔ b.val ⊔ c.val ⊔ d.val) ≤ 4 :=
  let ⟨s3, h30, h3l, h3len⟩ := exists_covSeries_sup3 a b c
  let ⟨s4, h40, h4l, h4len⟩ := covSeries_sup s3 h30 h3l d
  (ht_le_cov s4 h40 h4l).trans (by exact_mod_cast (by omega : s4.length ≤ 4))
end BoundedAC
end BoundedLattice
section OMLAC
variable {L : Type*} [CompleteOrthomodularLattice L] [IsACLattice L]
private lemma mod_icc {e : L} (he : height e < ⊤) : IsModularLattice (Set.Icc (⊥ : L) e) :=
  let _ : Fact ((⊥ : L) ≤ e) := ⟨bot_le⟩; let _ := finDim_icc he
  Order.isModularLattice_iff_semimodular.mpr ⟨inferInstance, inferInstance⟩
private lemma rk_sup_add_inf {e x y : L} (he : height e < ⊤) (hxe : x ≤ e) (hye : y ≤ e) :
    rank (x ⊔ y) + rank (x ⊓ y) = rank x + rank y := by
  let _ : Fact ((⊥ : L) ≤ e) := ⟨bot_le⟩; let _ := finDim_icc he
  have h := Order.rank_sup_add_rank_inf_eq_of_semimodular (⟨x, bot_le, hxe⟩ : Set.Icc (⊥ : L) e)
    ⟨y, bot_le, hye⟩; rw [rank_icc_bot, rank_icc_bot, rank_icc_bot, rank_icc_bot] at h; exact h
private lemma covBy_iff_rk {e x y : L} (he : height e < ⊤) (hxe : x ≤ e) (hye : y ≤ e) :
    x ⋖ y ↔ x ≤ y ∧ rank y = rank x + 1 := by
  let _ : Fact ((⊥ : L) ≤ e) := ⟨bot_le⟩; let _ := finDim_icc he
  rw [← covBy_icc_iff (x := (⟨x, bot_le, hxe⟩ : Set.Icc (⊥ : L) e)) (y := ⟨y, bot_le, hye⟩),
    covBy_iff_le_and_rank_eq_add_one, rank_icc_bot, rank_icc_bot]; rfl
private lemma atom_iff_rk1 {e x : L} (he : height e < ⊤) (hxe : x ≤ e) : IsAtom x ↔ rank x = 1 := by
  rw [← bot_covBy_iff, covBy_iff_rk he bot_le hxe, PaperLib.Order.rank_bot]; simp
private lemma rank_atom (p : Pts L) : rank p.val = 1 :=
  (atom_iff_rk1 ((ht_sup3_le p p p).trans_lt (WithTop.coe_lt_top 3))
    (le_sup_left.trans le_sup_left)).mp p.isAtom
private lemma rk_sup2 {p q : Pts L} (hpq : p ≠ q) : rank (p.val ⊔ q.val) = 2 := by
  rw [((covBy_iff_rk ((ht_sup3_le p q q).trans_lt (WithTop.coe_lt_top 3))
    (le_sup_left.trans le_sup_left) le_sup_left).mp (atom_covBy_sup hpq)).2, rank_atom]
private lemma rk_sup3 {p q r : Pts L} (hpq : p ≠ q) (hr : ¬ r.val ≤ p.val ⊔ q.val) :
    rank (p.val ⊔ q.val ⊔ r.val) = 3 := by
  rw [((covBy_iff_rk ((ht_sup3_le p q r).trans_lt (WithTop.coe_lt_top 3)) le_sup_left le_rfl).mp
    (HasCoveringProperty.covBy_sup_of_isAtom_not_le r.isAtom hr)).2, rk_sup2 hpq]
private lemma rk_sup4 {p q r s : Pts L} (hpq : p ≠ q) (hr : ¬ r.val ≤ p.val ⊔ q.val)
    (hs : ¬ s.val ≤ p.val ⊔ q.val ⊔ r.val) : rank (p.val ⊔ q.val ⊔ r.val ⊔ s.val) = 4 := by
  rw [((covBy_iff_rk ((ht_sup4_le p q r s).trans_lt (WithTop.coe_lt_top 4)) le_sup_left le_rfl).mp
    (HasCoveringProperty.covBy_sup_of_isAtom_not_le s.isAtom hs)).2, rk_sup3 hpq hr]
private lemma atom_inf_plane {P l₁ l₂ : L} (hP : height P < ⊤) (hrP : rank P = 3)
    (hl₁P : l₁ ≤ P) (hl₂P : l₂ ≤ P) (hr₁ : rank l₁ = 2) (hr₂ : rank l₂ = 2) (hne : l₁ ≠ l₂) :
    IsAtom (l₁ ⊓ l₂) := by
  have hlt := rk_strictMono hP (sup_le hl₁P hl₂P) (lt_of_le_of_ne le_sup_left fun heq ↦
    hne (eq_of_le_rk_eq hP hl₁P (le_sup_right.trans heq.symm.le) (hr₂.trans hr₁.symm)).symm)
  have hle := rk_mono hP le_rfl (sup_le hl₁P hl₂P); have hmod := rk_sup_add_inf hP hl₁P hl₂P
  exact (atom_iff_rk1 hP (inf_le_left.trans hl₁P)).mpr (by omega)
end OMLAC
end IntervalHelpers

/-! ### 2. Synthetic Projective Geometry of Atoms and Irreducibility -/

/-- The synthetic projective geometry on the atoms `Order.Orthoset.AtomOrthoset L` of a complete
orthomodular AC lattice `L`, with lines given by `line p q = {r | r.val ≤ p.val ⊔ q.val}`. -/
@[expose]
def atomProjectiveGeometry (L : Type u) [Order.CompleteOrthomodularLattice L]
    [Order.IsACLattice L] : Order.ProjectiveGeometry (Order.Orthoset.AtomOrthoset L) where
  line p q := {r | r.val ≤ p.val ⊔ q.val}; mem_line_left _ _ := le_sup_left
  line_comm _ _ := by ext _; simp only [Set.mem_ofPred_eq, sup_comm]
  line_diag p := Set.ext fun r ↦
    ⟨fun h ↦ Order.Orthoset.AtomOrthoset.ext
      ((p.isAtom.le_iff_eq r.isAtom.1).mp (sup_idem p.val ▸ h)),
     fun h ↦ h ▸ le_sup_left⟩
  line_eq_of_mem {p q r} hpq hr hrp := by
    ext _; simp only [Set.mem_ofPred_eq, sup_atom_eq hpq hrp.symm hr]
  veblen_join {a b c x r} hx hr := by
    let e : L := a.val ⊔ b.val ⊔ c.val; have he : Order.height e < ⊤ := lt_of_le_of_lt (ht_sup3_le a
      b c) (WithTop.coe_lt_top 3); let _ : Fact ((⊥ : L) ≤ e) := ⟨bot_le⟩; let _ : IsModularLattice
      (Set.Icc (⊥ : L) e) := mod_icc he; let _ : IsAtomistic (Set.Icc (⊥ : L) e) := atomistic_icc e;
      have hae : a.val ≤ e := le_sup_left.trans le_sup_left; have hbe : b.val ≤ e :=
      le_sup_right.trans le_sup_left; have hce : c.val ≤ e := le_sup_right; have hxe : x.val ≤ e :=
      hx.trans (sup_le hbe hce); have hre : r.val ≤ e := hr.trans (sup_le hae hxe); let mkAt (z :
      Pts L) (hz : z.val ≤ e) : {u : Set.Icc (⊥ : L) e // IsAtom u} := ⟨⟨z.val, bot_le, hz⟩,
      (atom_icc_iff _).mpr z.isAtom⟩; obtain ⟨y', hy', hry'⟩ := (Order.ProjectiveGeometry.ofLattice
      (Set.Icc (⊥ : L) e)).veblen_join (a := mkAt a hae) (b := mkAt b hbe) (c := mkAt c hce) (x :=
      mkAt x hxe) (r := mkAt r hre) ((Order.ProjectiveGeometry.mem_ofLattice_line _ _ _).mpr hx)
      ((Order.ProjectiveGeometry.mem_ofLattice_line _ _ _).mpr hr); exact ⟨⟨y'.val.val,
          (atom_icc_iff
      y'.val).mp y'.property⟩, (Order.ProjectiveGeometry.mem_ofLattice_line _ _ _).mp hy',
      (Order.ProjectiveGeometry.mem_ofLattice_line _ _ _).mp hry'⟩
private lemma atom_le_not_le {L : Type*} [Lattice L] [BoundedOrder L] [IsAtomistic L] {u v : L} (huv
  : u < v) : ∃ p : Pts L, p.val ≤ v ∧ ¬ p.val ≤ u :=
  (by by_contra! hall; exact huv.not_ge (le_iff_atom_le_imp.mpr fun a ha hav ↦ hall ⟨a, ha⟩ hav))
private lemma four_indep_atoms {L : Type u} [Lattice L] [BoundedOrder L] [Order.IsACLattice L] (hht
  : 4 ≤ Order.height (⊤ : L)) : ∃ p₀ p₁ p₂ p₃ : Pts L, ¬ p₁.val ≤ p₀.val ∧ ¬ p₂.val ≤ p₀.val ⊔
  p₁.val ∧ ¬ p₃.val ≤ p₀.val ⊔ p₁.val ⊔ p₂.val := by
  have ⟨s, hs⟩ : ∃ s : LTSeries L, 4 ≤ s.length := by
    by_contra! hlt
    have hle : Order.krullDim L ≤ 3 :=
      iSup_le fun s ↦ by exact_mod_cast Nat.lt_succ_iff.mp (hlt s)
    have h4 : (4 : WithBot ℕ∞) ≤ Order.krullDim L :=
      (by rw [← Order.height_top_eq_krullDim]; exact WithBot.coe_le_coe.mpr hht); exact absurd
      (h4.trans hle) (by decide)
  obtain ⟨p₀, hp₀, _⟩ := atom_le_not_le (s.strictMono
    (show (⟨0, by omega⟩ : Fin (s.length + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])); obtain ⟨p₁,
    hp₁, hp₁n⟩ := atom_le_not_le (s.strictMono
    (show (⟨1, by omega⟩ : Fin (s.length + 1)) < ⟨2, by omega⟩ by simp [Fin.lt_def])); obtain ⟨p₂,
    hp₂, hp₂n⟩ := atom_le_not_le (s.strictMono
    (show (⟨2, by omega⟩ : Fin (s.length + 1)) < ⟨3, by omega⟩ by simp [Fin.lt_def])); obtain ⟨p₃,
    hp₃, hp₃n⟩ := atom_le_not_le (s.strictMono
    (show (⟨3, by omega⟩ : Fin (s.length + 1)) < ⟨4, by omega⟩ by simp [Fin.lt_def])); have hs12 : s
    ⟨1, by omega⟩ ≤ s ⟨2, by omega⟩ := s.monotone (by simp [Fin.le_def]); have hs23 : s
    ⟨2, by omega⟩ ≤ s ⟨3, by omega⟩ := s.monotone (by simp [Fin.le_def]); refine ⟨p₀, p₁, p₂, p₃,
    fun h ↦ hp₁n (h.trans hp₀), fun h ↦ hp₂n (h.trans (sup_le (hp₀.trans hs12) hp₁)), fun h ↦ hp₃n
    (h.trans (sup_le (sup_le ((hp₀.trans hs12).trans hs23) (hp₁.trans hs23)) hp₂))⟩

/-- If `L` is a complete, product-irreducible, orthomodular AC lattice of height at least `4`,
then `atomProjectiveGeometry L` is an irreducible synthetic projective geometry. -/
theorem isIrreducible_atomProjectiveGeometry {L : Type u} [Order.CompleteOrthomodularLattice L]
    [Order.IsACLattice L] (hirr : Order.IsProductIrreducible L) (hht : 4 ≤ Order.height (⊤ : L)) :
    (atomProjectiveGeometry L).IsIrreducible := by
  obtain ⟨p₀, _, _, _, _, _, _⟩ := four_indep_atoms hht;
    rw [Order.ProjectiveGeometry.isIrreducible_iff]; refine ⟨⟨p₀⟩, fun p q hpq ↦ ?_⟩; by_contra!
    hno; let G := atomProjectiveGeometry L; let C : Set (Pts L) := {x | G.collinearRel p x}; have
    hpC : p ∈ C := G.collinearRel.refl p
  have hqC : q ∉ C := fun hcol ↦ by
    rcases (Order.ProjectiveGeometry.collinearRel_iff G p q).mp hcol with heq | ⟨r, hr, hrp, hrq⟩
    · exact hpq heq
    · exact hrq (hno r hr hrp)
  have horth : ∀ x ∈ C, ∀ y ∉ C, x.val ≤ y.valᶜ := fun x hx y hy ↦ (by
    have hncol : ¬ G.collinearRel x y := fun hxy ↦ hy (G.collinearRel.trans hx hxy); have hxy_ne : x
      ≠ y := fun h ↦ hncol (h ▸ G.collinearRel.refl x); have hsup_eq := orthomodular (le_sup_left :
      x.val ≤ x.val ⊔ y.val); have hinf_ne : (x.val ⊔ y.val) ⊓ x.valᶜ ≠ ⊥ := fun hb ↦
      (atom_covBy_sup hxy_ne).ne (by rw [hsup_eq, hb, sup_bot_eq]); obtain ⟨r₀, hr₀, hr₀le⟩ :=
      (eq_bot_or_exists_atom_le _).resolve_left hinf_ne; let r : Pts L := ⟨r₀, hr₀⟩; have hr_line :
      r ∈ G.line x y := hr₀le.trans inf_le_left; have hrx : r ≠ x := fun h ↦ hr₀.1 <| le_bot_iff.mp
      <| (le_inf (show r₀ ≤ x.val from (congrArg Order.Orthoset.AtomOrthoset.val h).le) (hr₀le.trans
      inf_le_right)).trans (Ortholattice.inf_compl_eq_bot x.val).le; have hry : r = y := (by
      by_contra hry; exact hncol ((Order.ProjectiveGeometry.collinearRel_iff G x y).mpr (Or.inr ⟨r,
        hr_line, hrx, hry⟩))); exact Ortholattice.le_compl_iff_le_compl.mpr (hry ▸ hr₀le.trans
      inf_le_right)); let e : L := sSup (Order.Orthoset.AtomOrthoset.val '' C); have hC_le : ∀ x ∈
    C, x.val ≤ e := fun x hx ↦ le_sSup ⟨x, hx, rfl⟩; have hD_le : ∀ y ∉ C, y.val ≤ eᶜ := fun y hy ↦
    Ortholattice.le_compl_iff_le_compl.mp (sSup_le fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ horth x hx y hy)
  have hdecomp : ∀ u : L, (u ⊓ e) ⊔ (u ⊓ eᶜ) = u := fun u ↦ le_antisymm (sup_le inf_le_left
    inf_le_left) <| le_iff_atom_le_imp.mpr fun a ha hau ↦ by
        by_cases haC : (⟨a, ha⟩ : Pts L) ∈ C
        · exact (le_inf hau (hC_le ⟨a, ha⟩ haC)).trans le_sup_left
        · exact (le_inf hau (hD_le ⟨a, ha⟩ haC)).trans le_sup_right
  have hinf_e : ∀ a b : L, a ≤ e → b ≤ eᶜ → (a ⊔ b) ⊓ e = a := fun a b ha hb ↦ (by
    have heb : e ≤ bᶜ := Ortholattice.le_compl_iff_le_compl.mp hb; rw [← inf_eq_right.mpr heb,
      sup_comm, ← inf_assoc, sup_inf_compl (ha.trans heb), inf_eq_left.mpr ha]); have hinf_ec : ∀ a
    b : L, a ≤ e → b ≤ eᶜ → (a ⊔ b) ⊓ eᶜ = b := fun a b ha hb ↦ (by
    have hea : eᶜ ≤ aᶜ := Ortholattice.compl_anti ha; rw [← inf_eq_right.mpr hea, ← inf_assoc,
      sup_inf_compl (hb.trans hea), inf_eq_left.mpr hb])
  let iso : L ≃o Set.Iic e × Set.Iic eᶜ :=
    ⟨⟨fun u ↦ (⟨u ⊓ e, inf_le_right⟩, ⟨u ⊓ eᶜ, inf_le_right⟩),
      fun ab ↦ ab.1.val ⊔ ab.2.val, hdecomp,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
        Prod.ext (Subtype.ext (hinf_e a b ha hb)) (Subtype.ext (hinf_ec a b ha hb))⟩,
     fun {u v} ↦ ⟨fun ⟨h1, h2⟩ ↦ by rw [← hdecomp u, ← hdecomp v]; exact sup_le_sup h1 h2,
      fun huv ↦ ⟨inf_le_inf_right e huv, inf_le_inf_right eᶜ huv⟩⟩⟩
  have hnt1 : Nontrivial (Set.Iic e) := ⟨⟨⟨⊥, bot_le⟩, ⟨p.val, hC_le p hpC⟩, fun h ↦ p.isAtom.1
    (congrArg Subtype.val h).symm⟩⟩; have hnt2 : Nontrivial (Set.Iic eᶜ) := ⟨⟨⟨⊥, bot_le⟩, ⟨q.val,
    hD_le q hqC⟩, fun h ↦ q.isAtom.1 (congrArg Subtype.val h).symm⟩⟩; exact hirr ⟨Set.Iic e, Set.Iic
    eᶜ, inferInstance, inferInstance, hnt1, hnt2, ⟨iso⟩⟩

/-! ### 3. Affine Space Off a Coatom Hyperplane, Spatial Desargues, and Dilatations -/
section AffineGeometry
open _root_.Order _root_.Order.Orthoset Projectivization
open PaperLib.Order (rank)
private local instance instUpperModAff {L : Type u} [Lattice L] [BoundedOrder L] [IsACLattice L] :
  IsUpperModularLattice L := isUpperModularLattice_of_isACLattice
private local instance instLowerModAff {L : Type u} [CompleteOrthomodularLattice L] [IsACLattice L]
  : IsLowerModularLattice L := isLowerModularLattice_of_oml_isACLattice
private abbrev AffPt {L : Type u} [CompleteOrthomodularLattice L] (o : Pts L) : Type u :=
  {x : Pts L // ¬ x.val ≤ o.valᶜ}
private abbrev DirPt {L : Type u} [CompleteOrthomodularLattice L] (o : Pts L) : Type u :=
  {d : Pts L // d.val ≤ o.valᶜ}
private lemma ne_v {α : Type*} {p : α → Prop} {a b : Subtype p} (h : a ≠ b) : a.val ≠ b.val :=
  Subtype.val_injective.ne h
private def oPt {L : Type u} [CompleteOrthomodularLattice L] (o : Pts L) : AffPt o := ⟨o, fun h ↦
  o.isAtom.1 (le_bot_iff.mp ((le_inf le_rfl h).trans (Ortholattice.inf_compl_eq_bot o.val).le))⟩
private lemma aff_ne_dir {L : Type u} [CompleteOrthomodularLattice L] {o : Pts L} (x : AffPt o)
    (d : DirPt o) : x.val ≠ d.val := fun h ↦ x.property (h ▸ d.property)
private def pLine {L : Type u} [CompleteOrthomodularLattice L] {o : Pts L} (x : AffPt o)
    (d : DirPt o) : Set (AffPt o) := {y | y.val.val ≤ x.val.val ⊔ d.val.val}
private lemma pLine_self {L : Type u} [CompleteOrthomodularLattice L] {o : Pts L} (x : AffPt o)
    (d : DirPt o) : x ∈ pLine x d := le_sup_left
section WithAC
variable {L : Type u} [CompleteOrthomodularLattice L] [IsACLattice L]
private lemma compl_covBy_top (o : Pts L) : o.valᶜ ⋖ ⊤ := by
  simpa only [Ortholattice.compl_bot] using covBy_compl_iff.mp o.isAtom.bot_covBy
private lemma inf_compl_covBy {o : Pts L} {m : L} (hm : ¬ m ≤ o.valᶜ) : m ⊓ o.valᶜ ⋖ m := by
  have hlt : o.valᶜ < o.valᶜ ⊔ m := lt_of_le_of_ne le_sup_left fun h ↦ hm (le_sup_right.trans
    h.symm.le); have htop : o.valᶜ ⊔ m = ⊤ := ((compl_covBy_top o).eq_or_eq hlt.le
    le_top).resolve_left hlt.ne'; rw [inf_comm]; exact inf_covBy_of_covBy_sup_left (htop ▸
    compl_covBy_top o)
private lemma atom_inf_compl {o : Pts L} {x y : AffPt o} (hxy : x ≠ y) :
    IsAtom ((x.val.val ⊔ y.val.val) ⊓ o.valᶜ) := by
  have he := (ht_sup3_le x.val y.val y.val).trans_lt (WithTop.coe_lt_top 3)
  have hcov := inf_compl_covBy (o := o) (m := x.val.val ⊔ y.val.val)
    fun h ↦ x.property (le_sup_left.trans h)
  have hrk := (covBy_iff_rk he (inf_le_left.trans le_sup_left) le_sup_left).mp hcov
  rw [rk_sup2 (ne_v hxy)] at hrk; exact (atom_iff_rk1 he (inf_le_left.trans le_sup_left)).mpr
    (by omega)
private def aDir {o : Pts L} {x y : AffPt o} (hxy : x ≠ y) : DirPt o :=
  ⟨⟨(x.val.val ⊔ y.val.val) ⊓ o.valᶜ, atom_inf_compl hxy⟩, inf_le_right⟩
private lemma aDir_val {o : Pts L} {x y : AffPt o} (hxy : x ≠ y) :
    (aDir hxy).val.val = (x.val.val ⊔ y.val.val) ⊓ o.valᶜ := rfl
private lemma aDir_symm {o : Pts L} {x y : AffPt o} (hxy : x ≠ y) :
    aDir hxy.symm = aDir hxy := by ext : 2; simp only [aDir_val, sup_comm]
private lemma eq_aDir_iff {o : Pts L} {x y : AffPt o} (hxy : x ≠ y) {d : DirPt o} :
    d = aDir hxy ↔ d.val.val ≤ x.val.val ⊔ y.val.val :=
  ⟨fun h ↦ h ▸ inf_le_left, fun hd ↦ by
    ext : 2; exact ((aDir hxy).val.isAtom.le_iff_eq d.val.isAtom.1).mp (le_inf hd d.property)⟩
private lemma sup_dir_eq {o : Pts L} {x y : AffPt o} {d : DirPt o} (hy : y ∈ pLine x d) :
    y.val.val ⊔ d.val.val = x.val.val ⊔ d.val.val := by
  simpa only [sup_comm] using sup_atom_eq (aff_ne_dir x d).symm (aff_ne_dir y d).symm
    (sup_comm x.val.val d.val.val ▸ hy)
private lemma pLine_eq {o : Pts L} {x y : AffPt o} {d : DirPt o} (hy : y ∈ pLine x d) :
    pLine y d = pLine x d := by ext z; simp only [pLine, Set.mem_ofPred_eq, sup_dir_eq hy]
private lemma pLine_comm {o : Pts L} {x y : AffPt o} {d : DirPt o} :
    y ∈ pLine x d ↔ x ∈ pLine y d :=
  ⟨fun h ↦ pLine_eq h ▸ pLine_self x d, fun h ↦ pLine_eq h ▸ pLine_self y d⟩
private lemma sup_dir_inf {o : Pts L} (x : AffPt o) (d : DirPt o) :
    (x.val.val ⊔ d.val.val) ⊓ o.valᶜ = d.val.val := by
  have he := (ht_sup3_le x.val d.val d.val).trans_lt (WithTop.coe_lt_top 3)
  have hcov := inf_compl_covBy (o := o) (m := x.val.val ⊔ d.val.val)
    fun h ↦ x.property (le_sup_left.trans h)
  have hrk := ((covBy_iff_rk he (inf_le_left.trans le_sup_left) le_sup_left).mp hcov).2
  rw [rk_sup2 (aff_ne_dir x d)] at hrk
  have hat : IsAtom ((x.val.val ⊔ d.val.val) ⊓ o.valᶜ) :=
    (atom_iff_rk1 he (inf_le_left.trans le_sup_left)).mpr (by omega)
  exact ((hat.le_iff_eq d.val.isAtom.1).mp (le_inf le_sup_right d.property)).symm
private lemma sup_aDir {o : Pts L} {x y : AffPt o} (hxy : x ≠ y) :
    x.val.val ⊔ y.val.val = x.val.val ⊔ (aDir hxy).val.val :=
  (sup_atom_eq (ne_v hxy) (aff_ne_dir x (aDir hxy)) inf_le_left).symm
private lemma pLine_of_le {o : Pts L} {x y z : AffPt o} (hxy : x ≠ y)
    (hz : z.val.val ≤ x.val.val ⊔ y.val.val) : z ∈ pLine x (aDir hxy) := by
  change z.val.val ≤ x.val.val ⊔ (aDir hxy).val.val; rwa [← sup_aDir hxy]
private lemma pLine_iff {o : Pts L} {x y : AffPt o} (hxy : x ≠ y) {d : DirPt o} :
    y ∈ pLine x d ↔ aDir hxy = d :=
  ⟨fun hy ↦ ((eq_aDir_iff hxy).mpr ((sup_atom_eq (aff_ne_dir x d) (ne_v hxy) hy).symm ▸
    le_sup_right)).symm, fun hd ↦ hd ▸ pLine_of_le hxy le_sup_right⟩
private lemma eq_pLine2 {o : Pts L} {d₁ d₂ : DirPt o} (hd : d₁ ≠ d₂) {x₁ x₂ z₁ z₂ : AffPt o}
    (hz₁1 : z₁ ∈ pLine x₁ d₁) (hz₁2 : z₁ ∈ pLine x₂ d₂) (hz₂1 : z₂ ∈ pLine x₁ d₁)
    (hz₂2 : z₂ ∈ pLine x₂ d₂) : z₁ = z₂ := by
  by_contra hne; exact hd (((pLine_iff hne).mp (pLine_eq hz₁1 ▸ hz₂1)).symm.trans ((pLine_iff
    hne).mp (pLine_eq hz₁2 ▸ hz₂2)))
private lemma exists_pLine_ne (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o : Pts L}
    (x : AffPt o) (d : DirPt o) : ∃ y ∈ pLine x d, y ≠ x := by
  obtain ⟨y₀, hy₀, hyx, hyd⟩ := ((ProjectiveGeometry.isIrreducible_iff (atomProjectiveGeometry
    L)).mp (isIrreducible_atomProjectiveGeometry hirr hht)).2 x.val d.val (aff_ne_dir x d)
  refine ⟨⟨y₀, fun hle ↦ x.property (le_sup_right.trans ((sup_atom_eq (aff_ne_dir x d).symm
    hyd.symm (sup_comm x.val.val d.val.val ▸ hy₀)).symm.le.trans (sup_le d.property hle)))⟩, hy₀,
    fun h ↦ hyx (congrArg Subtype.val h)⟩
private lemma inter_pLine {o : Pts L} {d₁ d₂ : DirPt o} (hd : d₁ ≠ d₂) {x q : AffPt o}
    (hq : q.val.val ≤ x.val.val ⊔ d₁.val.val ⊔ d₂.val.val) :
    ∃ z : AffPt o, z ∈ pLine x d₁ ∧ z ∈ pLine q d₂ := by
  have hd_ne : d₁.val ≠ d₂.val := ne_v hd; let P := d₁.val.val ⊔ d₂.val.val ⊔ x.val.val
  have hP_eq : x.val.val ⊔ d₁.val.val ⊔ d₂.val.val = P := by dsimp only [P]; ac_rfl
  have hP_ht := (ht_sup3_le d₁.val d₂.val x.val).trans_lt (WithTop.coe_lt_top 3)
  have hrP := rk_sup3 hd_ne fun hx ↦ x.property (hx.trans (sup_le d₁.property d₂.property))
  let l₁ := x.val.val ⊔ d₁.val.val; let l₂ := q.val.val ⊔ d₂.val.val
  have hl₁P : l₁ ≤ P := sup_le le_sup_right (le_sup_left.trans le_sup_left)
  have hl₂P : l₂ ≤ P := sup_le (hq.trans hP_eq.le) (le_sup_right.trans le_sup_left)
  have hne : l₁ ≠ l₂ := fun heq ↦ hd_ne <| AtomOrthoset.ext
    (by simpa only [l₁, l₂, sup_dir_inf] using congrArg (· ⊓ o.valᶜ) heq)
  have hat := atom_inf_plane hP_ht hrP hl₁P hl₂P (rk_sup2 (aff_ne_dir x d₁))
    (rk_sup2 (aff_ne_dir q d₂)) hne
  have hz_aff : ¬ l₁ ⊓ l₂ ≤ o.valᶜ := fun hle ↦ hd_ne <| AtomOrthoset.ext (by
    have h1 := (d₁.val.isAtom.le_iff_eq hat.1).mp (sup_dir_inf x d₁ ▸ le_inf inf_le_left hle)
    have h2 := (d₂.val.isAtom.le_iff_eq hat.1).mp (sup_dir_inf q d₂ ▸ le_inf inf_le_right hle)
    exact h1.symm.trans h2)
  exact ⟨⟨⟨l₁ ⊓ l₂, hat⟩, hz_aff⟩, inf_le_left, inf_le_right⟩
private lemma aff_not_le_ht3 (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o : Pts L}
    {u : L} (hu : height u ≤ 3) : ∃ r : AffPt o, ¬ r.val.val ≤ u := by
  obtain ⟨p₀, p₁, p₂, p₃, h01, h012, h0123⟩ := four_indep_atoms hht
  have ⟨w, hw⟩ : ∃ w : Pts L, ¬ w.val ≤ u := by
    by_contra! hall; let e₄ := p₀.val ⊔ p₁.val ⊔ p₂.val ⊔ p₃.val
    have he₄ := (ht_sup4_le p₀ p₁ p₂ p₃).trans_lt (WithTop.coe_lt_top 4)
    have hr4 : height e₄ = 4 := by
      rw [← coe_rk he₄ le_rfl, rk_sup4 (atom_ne_iff_not_le.mpr h01).symm h012 h0123]; rfl
    have hle : e₄ ≤ u := sup_le (sup_le (sup_le (hall p₀) (hall p₁)) (hall p₂)) (hall p₃)
    exact absurd (hr4 ▸ (height_mono hle).trans hu : (4 : ℕ∞) ≤ 3) (by decide)
  by_cases hwo : ¬ w.val ≤ o.valᶜ; · exact ⟨⟨w, hwo⟩, hw⟩
  push Not at hwo; obtain ⟨y, hy_mem, hy_ne⟩ := exists_pLine_ne hirr hht (oPt o) ⟨w, hwo⟩
  have hsup_eq : o.val ⊔ y.val.val = o.val ⊔ w.val := by
    have hd : aDir hy_ne.symm = ⟨w, hwo⟩ := (pLine_iff hy_ne.symm).mp hy_mem
    exact (sup_aDir hy_ne.symm).trans (congrArg (o.val ⊔ ·) (congrArg (fun z : DirPt o ↦ z.val.val)
      hd))
  by_cases hou : ¬ o.val ≤ u; · exact ⟨oPt o, hou⟩
  push Not at hou; exact ⟨y, fun hyu ↦ hw (le_sup_right.trans (hsup_eq.symm.le.trans (sup_le hou
    hyu)))⟩
private lemma ray_eq_of_le {u p q : Pts L} (hup : p ≠ u) (huq : q ≠ u) (hle : q.val ≤ u.val ⊔ p.val)
    : u.val ⊔ q.val = u.val ⊔ p.val := sup_atom_eq hup.symm huq.symm hle
private lemma join_eq_ray {u p p' : Pts L} (hup : p ≠ u) (hpp' : p ≠ p')
    (hp' : p'.val ≤ u.val ⊔ p.val) : p.val ⊔ p'.val = u.val ⊔ p.val :=
  (sup_atom_eq hup hpp' (sup_comm u.val p.val ▸ hp')).trans (sup_comm p.val u.val)
private lemma not_le_side {u x y : Pts L} (hux : x ≠ u) (huy : y ≠ u) (hxy : x ≠ y)
    (hray : u.val ⊔ x.val ≠ u.val ⊔ y.val) : ¬ u.val ≤ x.val ⊔ y.val := fun hu ↦ hray
  (ray_eq_of_le hux huy (le_sup_right.trans ((sup_atom_eq hxy hux hu).symm.le.trans
    (sup_comm _ _).le))).symm
private lemma side_ne_side {u x y x' y' : Pts L} (hux : x ≠ u) (huy : y ≠ u) (hxy : x ≠ y)
    (hxx' : x ≠ x') (hx' : x'.val ≤ u.val ⊔ x.val) (hray : u.val ⊔ x.val ≠ u.val ⊔ y.val) :
    x.val ⊔ y.val ≠ x'.val ⊔ y'.val := fun heq ↦ not_le_side hux huy hxy hray (le_sup_left.trans
  ((join_eq_ray hux hxx' hx').symm.trans (sup_atom_eq hxy hxx' (heq ▸ le_sup_left))).le)
private noncomputable def pImg {o u : Pts L} {a b : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u)
    (hbr_u : b.val.val ≤ u.val ⊔ a.val.val) (x : AffPt o) (hx : ¬ x.val.val ≤ u.val ⊔ a.val.val) :
    AffPt o := by
  have hux : x.val ≠ u := fun h ↦ hx (h ▸ le_sup_left); have hax : a ≠ x := fun h ↦ hx (h ▸
    le_sup_right); have hray : u.val ⊔ a.val.val ≠ u.val ⊔ x.val.val := fun heq ↦ hx (heq ▸
    le_sup_right); let d := aDir hax; let Q := a.val.val ⊔ x.val.val ⊔ u.val
  have hQ_ht := (ht_sup3_le a.val x.val u).trans_lt (WithTop.coe_lt_top 3)
  have hrQ := rk_sup3 (ne_v hax) (not_le_side hua hux (ne_v hax) hray)
  let l_u := u.val ⊔ x.val.val; let l_p := b.val.val ⊔ d.val.val
  have hl_u_Q : l_u ≤ Q := sup_le le_sup_right (le_sup_right.trans le_sup_left)
  have hl_p_Q : l_p ≤ Q := sup_le (hbr_u.trans (sup_le le_sup_right
    (le_sup_left.trans le_sup_left))) (inf_le_left.trans le_sup_left)
  have hlu_ne_lp : l_u ≠ l_p := fun heq ↦ hray <| (ray_eq_of_le hua hub hbr_u).symm.trans
    (ray_eq_of_le hux hub (le_sup_left.trans heq.symm.le))
  have hat := atom_inf_plane hQ_ht hrQ hl_u_Q hl_p_Q (rk_sup2 hux.symm) (rk_sup2 (aff_ne_dir b d))
    hlu_ne_lp
  have hy_aff : ¬ l_u ⊓ l_p ≤ o.valᶜ := fun hle ↦ by
    have hd_eq : l_u ⊓ l_p = d.val.val := (d.val.isAtom.le_iff_eq hat.1).mp
      (sup_dir_inf b d ▸ le_inf inf_le_right hle)
    have h1 : x.val.val ⊔ d.val.val = x.val.val ⊔ u.val := sup_atom_eq hux (aff_ne_dir x d)
      ((hd_eq ▸ inf_le_left).trans (sup_comm u.val x.val.val).le)
    have h2 : x.val.val ⊔ d.val.val = x.val.val ⊔ a.val.val := sup_atom_eq (ne_v hax.symm)
      (aff_ne_dir x d) (sup_comm a.val.val x.val.val ▸ inf_le_left)
    exact hray (ray_eq_of_le hux hua (le_sup_right.trans ((h2.symm.trans h1).trans
      (sup_comm _ _)).le))
  exact ⟨⟨l_u ⊓ l_p, hat⟩, hy_aff⟩
private lemma pImg_ray {o u : Pts L} {a b : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u)
    (hbr_u : b.val.val ≤ u.val ⊔ a.val.val) (x : AffPt o) (hx : ¬ x.val.val ≤ u.val ⊔ a.val.val) :
    (pImg hua hub hbr_u x hx).val.val ≤ u.val ⊔ x.val.val := inf_le_left
private lemma pImg_par {o u : Pts L} {a b : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u)
    (hbr_u : b.val.val ≤ u.val ⊔ a.val.val) (x : AffPt o) (hx : ¬ x.val.val ≤ u.val ⊔ a.val.val) :
    pImg hua hub hbr_u x hx ∈ pLine b (aDir (show a ≠ x from fun h ↦ hx (h ▸ le_sup_right))) :=
  inf_le_right
private lemma pImg_ne_u {o u : Pts L} {a b : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u)
    (hbr_u : b.val.val ≤ u.val ⊔ a.val.val) (x : AffPt o) (hx : ¬ x.val.val ≤ u.val ⊔ a.val.val) :
    (pImg hua hub hbr_u x hx).val ≠ u := fun h ↦ hx (by
  have hax : a ≠ x := fun hEq ↦ hx (hEq ▸ le_sup_right); let d := aDir hax
  have hu_lp : u.val ≤ b.val.val ⊔ d.val.val := (congrArg AtomOrthoset.val h) ▸
    pImg_par hua hub hbr_u x hx
  have h1 : b.val.val ⊔ u.val = b.val.val ⊔ d.val.val := sup_atom_eq (aff_ne_dir b d) hub hu_lp
  have hd_ua : d.val.val ≤ u.val ⊔ a.val.val := le_sup_right.trans <| h1.symm.le.trans <|
    (sup_comm b.val.val u.val).le.trans (ray_eq_of_le hua hub hbr_u).le
  exact le_sup_right.trans ((sup_aDir hax).le.trans (sup_le le_sup_right hd_ua)))
private lemma pImg_not_ray {o u : Pts L} {a b : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u)
    (hbr_u : b.val.val ≤ u.val ⊔ a.val.val) (x : AffPt o) (hx : ¬ x.val.val ≤ u.val ⊔ a.val.val) :
    ¬ (pImg hua hub hbr_u x hx).val.val ≤ u.val ⊔ b.val.val := fun hle ↦ hx (by
  have hux : x.val ≠ u := fun h ↦ hx (h ▸ le_sup_left)
  have hray_eq := ray_eq_of_le hux (pImg_ne_u hua hub hbr_u x hx) (pImg_ray hua hub hbr_u x hx)
  exact le_sup_right.trans (hray_eq.symm.le.trans ((sup_le le_sup_left hle).trans
    (ray_eq_of_le hua hub hbr_u).le)))
private lemma pImg_ne_self {o u : Pts L} {a b : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u)
    (hab : a ≠ b) (hbr_u : b.val.val ≤ u.val ⊔ a.val.val) (x : AffPt o)
    (hx : ¬ x.val.val ≤ u.val ⊔ a.val.val) : x ≠ pImg hua hub hbr_u x hx := fun heq ↦ hx (by
  have hax : a ≠ x := fun h ↦ hx (h ▸ le_sup_right)
  have hx_b : x ∈ pLine b (aDir hax) := (congrArg (fun z : AffPt o ↦ z.val.val) heq).le.trans
    (pImg_par hua hub hbr_u x hx)
  have hb_a : b ∈ pLine a (aDir hax) := pLine_eq ((pLine_iff hax).mpr rfl) ▸ pLine_comm.mp hx_b
  have hdir_eq : aDir hab = aDir hax := (pLine_iff hab).mp hb_a
  have hd_val : (aDir hax).val.val = (aDir hab).val.val :=
    congrArg (fun z : DirPt o ↦ z.val.val) hdir_eq.symm
  have hd_ua : (aDir hax).val.val ≤ u.val ⊔ a.val.val := (hd_val.le.trans inf_le_left).trans
    (sup_le le_sup_right hbr_u)
  exact le_sup_right.trans ((sup_aDir hax).le.trans (sup_le le_sup_right hd_ua)))
private lemma desargues_ncop {o u : Pts L} {a b c a' b' c' : AffPt o} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (ha'b' : a' ≠ b') (hb'c' : b' ≠ c') (ha'c' : a' ≠ c') (hua : a.val ≠ u)
    (huc : c.val ≠ u) (haa' : a ≠ a') (ha' : a'.val.val ≤ u.val ⊔ a.val.val)
    (hb' : b'.val.val ≤ u.val ⊔ b.val.val) (hc' : c'.val.val ≤ u.val ⊔ c.val.val)
    (hrac : u.val ⊔ a.val.val ≠ u.val ⊔ c.val.val) (hpab : aDir hab = aDir ha'b')
    (hpbc : aDir hbc = aDir hb'c') (hncol : aDir hab ≠ aDir hbc)
    (hncop : ¬ u.val ≤ a.val.val ⊔ b.val.val ⊔ c.val.val) : aDir hac = aDir ha'c' := by
  let d₁ := aDir hab; let d₂ := aDir hbc
  have hc_nle : ¬ c.val.val ≤ a.val.val ⊔ b.val.val := fun hle ↦ hncol (by
    have hc_par : c ∈ pLine b d₁ := pLine_eq ((pLine_iff hab).mpr rfl) ▸ pLine_of_le hab hle
    exact ((pLine_iff hbc).mp hc_par).symm)
  have hc'_nle : ¬ c'.val.val ≤ a'.val.val ⊔ b'.val.val := fun hle ↦ hncol (by
    have hc'_par : c' ∈ pLine b' d₁ := pLine_eq ((pLine_iff ha'b').mpr hpab.symm) ▸ (hpab ▸
      pLine_of_le ha'b' hle); exact (hpbc.trans ((pLine_iff hb'c').mp hc'_par)).symm)
  let P := a.val.val ⊔ b.val.val ⊔ c.val.val; let P' := a'.val.val ⊔ b'.val.val ⊔ c'.val.val
  let S := P ⊔ u.val; have hS_ht := (ht_sup4_le a.val b.val c.val u).trans_lt (WithTop.coe_lt_top 4)
  have hrP := rk_sup3 (ne_v hab) hc_nle; have hrP' := rk_sup3 (ne_v ha'b') hc'_nle
  have hrS := rk_sup4 (ne_v hab) hc_nle hncop; have hPS : P ≤ S := le_sup_left
  have hP'S : P' ≤ S := sup_le (sup_le (ha'.trans (sup_le le_sup_right
    ((le_sup_left.trans le_sup_left).trans le_sup_left))) (hb'.trans (sup_le le_sup_right
    ((le_sup_right.trans le_sup_left).trans le_sup_left)))) (hc'.trans (sup_le le_sup_right
    (le_sup_right.trans le_sup_left)))
  have hPP'_eq_S : P ⊔ P' = S := le_antisymm (sup_le hPS hP'S) <| sup_le le_sup_left <|
    (le_sup_left.trans (join_eq_ray hua (ne_v haa') ha').symm.le).trans (sup_le
    ((le_sup_left.trans le_sup_left).trans le_sup_left) ((le_sup_left.trans le_sup_left).trans
    le_sup_right))
  have hmod := rk_sup_add_inf hS_ht hPS hP'S; rw [hPP'_eq_S, hrS, hrP, hrP'] at hmod
  have hr_inf : rank (P ⊓ P') = 2 := by omega
  have hd₁_PP' : d₁.val.val ≤ P ⊓ P' := le_inf (inf_le_left.trans le_sup_left)
    (((eq_aDir_iff ha'b').mp hpab).trans le_sup_left)
  have hd₂_PP' : d₂.val.val ≤ P ⊓ P' := le_inf (inf_le_left.trans (sup_le
    (le_sup_right.trans le_sup_left) le_sup_right)) (((eq_aDir_iff hb'c').mp hpbc).trans
    (sup_le (le_sup_right.trans le_sup_left) le_sup_right))
  have hPP'_compl : P ⊓ P' ≤ o.valᶜ := by
    have hd_eq := eq_of_le_rk_eq hS_ht (inf_le_left.trans hPS) (sup_le hd₁_PP' hd₂_PP')
      ((rk_sup2 (ne_v hncol)).trans hr_inf.symm); exact hd_eq ▸ sup_le d₁.property d₂.property
  let Q := a.val.val ⊔ c.val.val ⊔ u.val; have hQS : Q ≤ S := sup_le (sup_le ((le_sup_left.trans
    le_sup_left).trans le_sup_left) (le_sup_right.trans le_sup_left)) le_sup_right
  have hQ_ht := (height_mono hQS).trans_lt hS_ht
  have hrQ := rk_sup3 (ne_v hac) (not_le_side hua huc (ne_v hac) hrac)
  let l := a.val.val ⊔ c.val.val; let l' := a'.val.val ⊔ c'.val.val
  have hl'Q : l' ≤ Q := sup_le (ha'.trans (sup_le le_sup_right (le_sup_left.trans le_sup_left)))
    (hc'.trans (sup_le le_sup_right (le_sup_right.trans le_sup_left)))
  have hat := atom_inf_plane hQ_ht hrQ le_sup_left hl'Q (rk_sup2 (ne_v hac)) (rk_sup2 (ne_v ha'c'))
    (side_ne_side hua huc (ne_v hac) (ne_v haa') ha' hrac)
  have hw_compl : l ⊓ l' ≤ o.valᶜ := (inf_le_inf (sup_le (le_sup_left.trans le_sup_left)
    le_sup_right) (sup_le (le_sup_left.trans le_sup_left) le_sup_right)).trans hPP'_compl
  let w : DirPt o := ⟨⟨l ⊓ l', hat⟩, hw_compl⟩
  exact ((eq_aDir_iff hac (d := w)).mpr inf_le_left).symm.trans
    ((eq_aDir_iff ha'c' (d := w)).mpr inf_le_right)
private lemma desargues (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o u : Pts L}
    {a b c a' b' c' : AffPt o} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ha'b' : a' ≠ b')
    (hb'c' : b' ≠ c') (ha'c' : a' ≠ c') (hua : a.val ≠ u) (hub : b.val ≠ u) (huc : c.val ≠ u)
    (hua' : a'.val ≠ u) (haa' : a ≠ a') (ha' : a'.val.val ≤ u.val ⊔ a.val.val)
    (hb' : b'.val.val ≤ u.val ⊔ b.val.val) (hc' : c'.val.val ≤ u.val ⊔ c.val.val)
    (hrab : u.val ⊔ a.val.val ≠ u.val ⊔ b.val.val) (hrbc : u.val ⊔ b.val.val ≠ u.val ⊔ c.val.val)
    (hrac : u.val ⊔ a.val.val ≠ u.val ⊔ c.val.val) (hpab : aDir hab = aDir ha'b')
    (hpbc : aDir hbc = aDir hb'c') : aDir hac = aDir ha'c' := by
  by_cases hncol : aDir hab = aDir hbc
  · let d := aDir hab; have hc_ab : c ∈ pLine a d := pLine_eq ((pLine_iff hab).mpr rfl) ▸
      ((pLine_iff hbc).mpr hncol.symm); have hc'_ab' : c' ∈ pLine a' d := pLine_eq ((pLine_iff
      ha'b').mpr hpab.symm) ▸ ((pLine_iff hb'c').mpr (hncol ▸ hpbc.symm))
    exact ((pLine_iff hac).mp hc_ab).trans ((pLine_iff ha'c').mp hc'_ab').symm
  let P := a.val.val ⊔ b.val.val ⊔ c.val.val
  by_cases hncop : ¬ u.val ≤ P
  · exact desargues_ncop hab hbc hac ha'b' hb'c' ha'c' hua huc haa' ha' hb' hc' hrac hpab hpbc hncol
      hncop
  · push Not at hncop; have hP_ht_le : height P ≤ 3 := ht_sup3_le a.val b.val c.val
    have hP_ht := hP_ht_le.trans_lt (WithTop.coe_lt_top 3)
    have hc_nle : ¬ c.val.val ≤ a.val.val ⊔ b.val.val := fun hle ↦ hncol (by
      have hc_par : c ∈ pLine b (aDir hab) := pLine_eq ((pLine_iff hab).mpr rfl) ▸
        pLine_of_le hab hle; exact ((pLine_iff hbc).mp hc_par).symm)
    have hrP : rank P = 3 := rk_sup3 (ne_v hab) hc_nle
    obtain ⟨r, hrP_not⟩ := aff_not_le_ht3 hirr hht (o := o) hP_ht_le
    have haP : a.val.val ≤ P := le_sup_left.trans le_sup_left
    have hbP : b.val.val ≤ P := le_sup_right.trans le_sup_left; have hcP : c.val.val ≤ P :=
      le_sup_right; have har : a ≠ r := fun h ↦ hrP_not (h ▸ haP)
    have hbr : b ≠ r := fun h ↦ hrP_not (h ▸ hbP); have hrc : r ≠ c := fun h ↦ hrP_not (h.symm ▸
      hcP); have hur : r.val ≠ u := fun h ↦ hrP_not (h ▸ hncop)
    have hr_ua : ¬ r.val.val ≤ u.val ⊔ a.val.val := fun h ↦ hrP_not (h.trans (sup_le hncop haP))
    let r' := pImg hua hua' ha' r hr_ua; have hr'_u : r'.val ≠ u := pImg_ne_u hua hua' ha' r hr_ua
    have hr'_ray : r'.val.val ≤ u.val ⊔ r.val.val := pImg_ray hua hua' ha' r hr_ua
    have hr'_P_not : ¬ r'.val.val ≤ P := fun hle ↦ hrP_not <| le_sup_right.trans
      ((ray_eq_of_le hur hr'_u hr'_ray).symm.le.trans (sup_le hncop hle))
    have ha'r' : a' ≠ r' := fun h ↦ hr'_P_not (h ▸ ha'.trans (sup_le hncop haP))
    have hb'r' : b' ≠ r' := fun h ↦ hr'_P_not (h ▸ hb'.trans (sup_le hncop hbP))
    have hr'c' : r' ≠ c' := fun h ↦ hr'_P_not (h ▸ hc'.trans (sup_le hncop hcP))
    have hrr' : r ≠ r' := pImg_ne_self hua hua' haa' ha' r hr_ua
    have hpar_ar : aDir har = aDir ha'r' := ((pLine_iff ha'r').mp (pImg_par hua hua' ha' r
      hr_ua)).symm; have hpar_ra : aDir har.symm = aDir ha'r'.symm := (aDir_symm har).trans
      (hpar_ar.trans (aDir_symm ha'r').symm)
    have hray_br : u.val ⊔ b.val.val ≠ u.val ⊔ r.val.val := fun heq ↦ hrP_not (le_sup_right.trans
      (heq.symm.le.trans (sup_le hncop hbP)))
    have hray_cr : u.val ⊔ c.val.val ≠ u.val ⊔ r.val.val := fun heq ↦ hrP_not (le_sup_right.trans
      (heq.symm.le.trans (sup_le hncop hcP)))
    have hlift : ∀ {x y : AffPt o}, (hxy : x ≠ y) → x.val.val ≤ P → y.val.val ≤ P → x.val ≠ u →
        y.val ≠ u → u.val ⊔ x.val.val ≠ u.val ⊔ y.val.val →
        ¬ u.val ≤ x.val.val ⊔ y.val.val ⊔ r.val.val := fun {x y} hxy hxP hyP hux huy hray hu_le ↦ by
      have hxyu_eq : x.val.val ⊔ y.val.val ⊔ u.val = P := eq_of_le_rk_eq hP_ht le_rfl (sup_le
        (sup_le hxP hyP) hncop) ((rk_sup3 (ne_v hxy) (not_le_side hux huy (ne_v hxy) hray)).trans
        hrP.symm)
      let Q' := x.val.val ⊔ y.val.val ⊔ r.val.val
      have hQ'_ht_le : height Q' ≤ 3 := ht_sup3_le x.val y.val r.val
      have hQ'_ht := hQ'_ht_le.trans_lt (WithTop.coe_lt_top 3)
      have hP_le_Q' : P ≤ Q' := hxyu_eq ▸ sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_right.trans le_sup_left)) hu_le
      have hrQ'_le : rank Q' ≤ 3 := Nat.cast_le.mp ((coe_rk hQ'_ht le_rfl) ▸ hQ'_ht_le)
      have hP_le_rk := rk_mono hQ'_ht le_rfl hP_le_Q'
      exact hrP_not ((eq_of_le_rk_eq hQ'_ht le_rfl hP_le_Q' (by omega)) ▸ le_sup_right)
    have hncol_rab : aDir har.symm ≠ aDir hab := fun heq ↦ hrP_not <| (pLine_comm.mp
      ((pLine_iff har.symm).mpr heq)).trans ((sup_aDir hab).symm.le.trans (sup_le haP hbP))
    have hncop_rab : ¬ u.val ≤ r.val.val ⊔ a.val.val ⊔ b.val.val := by
      have h := hlift hab haP hbP hua hub hrab
      rwa [show a.val.val ⊔ b.val.val ⊔ r.val.val = r.val.val ⊔ a.val.val ⊔ b.val.val by ac_rfl]
        at h
    have hpar_rb := desargues_ncop har.symm hab hbr.symm ha'r'.symm ha'b' hb'r'.symm hur hub hrr'
      hr'_ray ha' hb' hray_br.symm hpar_ra hpab hncol_rab hncop_rab
    have hncol_rbc : aDir hbr.symm ≠ aDir hbc := fun heq ↦ hrP_not <| (pLine_comm.mp
      ((pLine_iff hbr.symm).mpr heq)).trans ((sup_aDir hbc).symm.le.trans (sup_le hbP hcP))
    have hncop_rbc : ¬ u.val ≤ r.val.val ⊔ b.val.val ⊔ c.val.val := by
      have h := hlift hbc hbP hcP hub huc hrbc
      rwa [show b.val.val ⊔ c.val.val ⊔ r.val.val = r.val.val ⊔ b.val.val ⊔ c.val.val by ac_rfl]
        at h
    have hpar_rc : aDir hrc = aDir hr'c' := desargues_ncop hbr.symm hbc hrc hb'r'.symm hb'c' hr'c'
      hur huc hrr' hr'_ray hb' hc' hray_cr.symm hpar_rb hpbc hncol_rbc hncop_rbc
    have hncol_arc : aDir har ≠ aDir hrc := fun heq ↦ hrP_not (by
      have hc_a : c ∈ pLine a (aDir har) := pLine_eq ((pLine_iff har).mpr rfl) ▸ (pLine_iff hrc).mpr
        heq.symm; have hdir_ac : aDir hac = aDir har := (pLine_iff hac).mp hc_a; exact
        le_sup_right.trans ((sup_aDir har).le.trans (hdir_ac ▸ (sup_aDir hac).symm.le.trans (sup_le
        haP hcP))))
    have hncop_arc : ¬ u.val ≤ a.val.val ⊔ r.val.val ⊔ c.val.val := by
      have h := hlift hac haP hcP hua huc hrac
      rwa [show a.val.val ⊔ c.val.val ⊔ r.val.val = a.val.val ⊔ r.val.val ⊔ c.val.val by ac_rfl]
        at h
    exact desargues_ncop har hrc hac ha'r' hr'c' ha'c' hua huc haa' ha' hr'_ray hc' hrac hpar_ar
      hpar_rc hncol_arc hncop_arc
private lemma pImg_eq_iff {o u : Pts L} {a b : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u)
    (hbr_u : b.val.val ≤ u.val ⊔ a.val.val) {x y : AffPt o} (hx : ¬ x.val.val ≤ u.val ⊔ a.val.val) :
    y = pImg hua hub hbr_u x hx ↔ y.val.val ≤ u.val ⊔ x.val.val ∧
      y ∈ pLine b (aDir (show a ≠ x from fun h ↦ hx (h ▸ le_sup_right))) := by
  refine ⟨fun h ↦ h ▸ ⟨pImg_ray hua hub hbr_u x hx, pImg_par hua hub hbr_u x hx⟩, fun ⟨hy_ray,
    hy_par⟩ ↦ ?_⟩; let y₀ := pImg hua hub hbr_u x hx; by_contra hne
  have hux : x.val ≠ u := fun h ↦ hx (h ▸ le_sup_left); have hax : a ≠ x := fun h ↦ hx (h ▸
    le_sup_right); have hy₀_u := pImg_ne_u hua hub hbr_u x hx
  have hray_eq := ray_eq_of_le hux hy₀_u (pImg_ray hua hub hbr_u x hx)
  have h1 : y₀.val.val ⊔ y.val.val = u.val ⊔ x.val.val := (sup_atom_eq hy₀_u (ne_v hne).symm
    (hy_ray.trans (hray_eq.symm.le.trans (sup_comm _ _).le))).trans ((sup_comm _ _).trans hray_eq)
  have h2 : y₀.val.val ⊔ y.val.val = b.val.val ⊔ (aDir hax).val.val := by
    have hy₀_par := pImg_par hua hub hbr_u x hx; have hdir : aDir (Ne.symm hne) = aDir hax :=
      (pLine_iff (Ne.symm hne)).mp (pLine_eq hy₀_par ▸ hy_par); exact (sup_aDir (Ne.symm hne)).trans
      ((congrArg (y₀.val.val ⊔ ·) (congrArg (fun z : DirPt o ↦ z.val.val) hdir)).trans (sup_dir_eq
      hy₀_par))
  have hb_ux : b.val.val ≤ u.val ⊔ x.val.val := le_sup_left.trans (h2.symm.trans h1).le
  have hray_eq := (ray_eq_of_le hua hub hbr_u).symm.trans (ray_eq_of_le hux hub hb_ux)
  exact hx (hray_eq ▸ le_sup_right)
private lemma pImg_symm {o u : Pts L} {a b : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u)
    (hbr_u : b.val.val ≤ u.val ⊔ a.val.val) (x : AffPt o) (hx : ¬ x.val.val ≤ u.val ⊔ a.val.val) :
    pImg hub hua ((ray_eq_of_le hua hub hbr_u).symm ▸ le_sup_right) (pImg hua hub hbr_u x hx)
      (pImg_not_ray hua hub hbr_u x hx) = x := by
  symm; rw [pImg_eq_iff]; let y := pImg hua hub hbr_u x hx
  have hux : x.val ≠ u := fun h ↦ hx (h ▸ le_sup_left); have hax : a ≠ x := fun h ↦ hx (h ▸
    le_sup_right); have hby : b ≠ y := fun h ↦ pImg_not_ray hua hub hbr_u x hx
    ((congrArg (fun z : AffPt o ↦ z.val.val) h.symm).le.trans le_sup_right)
  have hdir : aDir hby = aDir hax := (pLine_iff hby).mp (pImg_par hua hub hbr_u x hx)
  exact ⟨le_sup_right.trans (ray_eq_of_le hux (pImg_ne_u hua hub hbr_u x hx) (pImg_ray hua hub hbr_u
    x hx)).symm.le, (pLine_iff hax).mpr hdir.symm⟩
private lemma pImg_dir_eq (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o u : Pts L}
    {a b : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u) (hab : a ≠ b)
    (hbr_u : b.val.val ≤ u.val ⊔ a.val.val) {x₁ x₂ : AffPt o} (hx₁ : ¬ x₁.val.val ≤ u.val ⊔
    a.val.val) (hx₂ : ¬ x₂.val.val ≤ u.val ⊔ a.val.val) (hx₁₂ : x₁ ≠ x₂) :
    ∃ hy₁₂ : pImg hua hub hbr_u x₁ hx₁ ≠ pImg hua hub hbr_u x₂ hx₂, aDir hy₁₂ = aDir hx₁₂ := by
  let y₁ := pImg hua hub hbr_u x₁ hx₁; let y₂ := pImg hua hub hbr_u x₂ hx₂
  have hy₁₂ : y₁ ≠ y₂ := fun heq ↦ hx₁₂ (by
    have h1 := pImg_symm hua hub hbr_u x₁ hx₁; have h2 := pImg_symm hua hub hbr_u x₂ hx₂
    have h3 : ∀ (z₁ z₂ : AffPt o) (hz₁ : ¬ z₁.val.val ≤ u.val ⊔ b.val.val)
        (hz₂ : ¬ z₂.val.val ≤ u.val ⊔ b.val.val), z₁ = z₂ →
        pImg hub hua ((ray_eq_of_le hua hub hbr_u).symm ▸ le_sup_right) z₁ hz₁ =
        pImg hub hua ((ray_eq_of_le hua hub hbr_u).symm ▸ le_sup_right) z₂ hz₂ := by
      rintro z _ _ _ rfl; rfl
    exact h1.symm.trans ((h3 y₁ y₂ _ _ heq).trans h2))
  refine ⟨hy₁₂, ?_⟩; have hux₁ : x₁.val ≠ u := fun h ↦ hx₁ (h ▸ le_sup_left)
  have hux₂ : x₂.val ≠ u := fun h ↦ hx₂ (h ▸ le_sup_left)
  by_cases hsame : x₂.val.val ≤ u.val ⊔ x₁.val.val
  · have hy₁_u := pImg_ne_u hua hub hbr_u x₁ hx₁; have hy₂_u := pImg_ne_u hua hub hbr_u x₂ hx₂
    have hjoin₁ : x₁.val.val ⊔ x₂.val.val = u.val ⊔ x₁.val.val := join_eq_ray hux₁ (ne_v hx₁₂) hsame
    have hy₂_ux₁ : y₂.val.val ≤ u.val ⊔ y₁.val.val := (pImg_ray hua hub hbr_u x₂ hx₂).trans
      ((ray_eq_of_le hux₁ hux₂ hsame).le.trans (ray_eq_of_le hux₁ hy₁_u
      (pImg_ray hua hub hbr_u x₁ hx₁)).symm.le)
    have hjoin₂ : y₁.val.val ⊔ y₂.val.val = u.val ⊔ x₁.val.val := (join_eq_ray hy₁_u (ne_v hy₁₂)
      hy₂_ux₁).trans (ray_eq_of_le hux₁ hy₁_u (pImg_ray hua hub hbr_u x₁ hx₁))
    ext : 2; change (y₁.val.val ⊔ y₂.val.val) ⊓ o.valᶜ = (x₁.val.val ⊔ x₂.val.val) ⊓ o.valᶜ
    rw [hjoin₁, hjoin₂]
  · have hax₁ : a ≠ x₁ := fun h ↦ hx₁ (h ▸ le_sup_right); have hax₂ : a ≠ x₂ := fun h ↦ hx₂ (h ▸
      le_sup_right); have hby₁ : b ≠ y₁ := fun h ↦ pImg_not_ray hua hub hbr_u x₁ hx₁
      ((congrArg (fun z : AffPt o ↦ z.val.val) h.symm).le.trans le_sup_right)
    have hby₂ : b ≠ y₂ := fun h ↦ pImg_not_ray hua hub hbr_u x₂ hx₂
      ((congrArg (fun z : AffPt o ↦ z.val.val) h.symm).le.trans le_sup_right)
    have hpar₁ : aDir hax₁.symm = aDir hby₁.symm := by
      rw [aDir_symm hax₁, aDir_symm hby₁]; exact ((pLine_iff hby₁).mp (pImg_par hua hub hbr_u x₁
        hx₁)).symm
    have hpar₂ : aDir hax₂ = aDir hby₂ := ((pLine_iff hby₂).mp (pImg_par hua hub hbr_u x₂ hx₂)).symm
    have hray₁ : u.val ⊔ x₁.val.val ≠ u.val ⊔ a.val.val := fun heq ↦ hx₁ (heq ▸ le_sup_right)
    have hray₂ : u.val ⊔ a.val.val ≠ u.val ⊔ x₂.val.val := fun heq ↦ hx₂ (heq ▸ le_sup_right)
    have hray₁₂ : u.val ⊔ x₁.val.val ≠ u.val ⊔ x₂.val.val := fun heq ↦ hsame (heq ▸ le_sup_right)
    exact (desargues hirr hht hax₁.symm hax₂ hx₁₂ hby₁.symm hby₂ hy₁₂ hux₁ hua hux₂
      (pImg_ne_u hua hub hbr_u x₁ hx₁) (pImg_ne_self hua hub hab hbr_u x₁ hx₁)
      (pImg_ray hua hub hbr_u x₁ hx₁) hbr_u (pImg_ray hua hub hbr_u x₂ hx₂) hray₁ hray₂ hray₁₂
      hpar₁ hpar₂).symm
private lemma pImg_indep (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o u : Pts L}
    {a b r : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u) (hab : a ≠ b)
    (hbr_u : b.val.val ≤ u.val ⊔ a.val.val) (hr : ¬ r.val.val ≤ u.val ⊔ a.val.val) {x : AffPt o}
    (hx_a : ¬ x.val.val ≤ u.val ⊔ a.val.val) (hx_r : ¬ x.val.val ≤ u.val ⊔ r.val.val) :
    pImg (fun h ↦ hr (h ▸ le_sup_left)) (pImg_ne_u hua hub hbr_u r hr)
      (pImg_ray hua hub hbr_u r hr) x hx_r = pImg hua hub hbr_u x hx_a := by
  symm; rw [pImg_eq_iff]; have hrx : r ≠ x := fun h ↦ hx_r (h ▸ le_sup_right)
  obtain ⟨_, hdir⟩ := pImg_dir_eq hirr hht hua hub hab hbr_u hr hx_a hrx
  exact ⟨pImg_ray hua hub hbr_u x hx_a, (pLine_iff _).mpr hdir⟩
private structure Dil (o : Pts L) extends AffPt o ≃ AffPt o where
  map_dir : ∀ {x y : AffPt o} (h : x ≠ y), aDir (toEquiv.injective.ne h) = aDir h
private instance instEquivLikeDilatation (o : Pts L) : EquivLike (Dil o) (AffPt o) (AffPt o) where
  coe σ := σ.toEquiv; inv σ := σ.toEquiv.symm
  left_inv σ := σ.toEquiv.left_inv; right_inv σ := σ.toEquiv.right_inv
  coe_injective' σ τ h _ := by cases σ; cases τ; congr; exact Equiv.ext (congrFun h)
@[ext]
private lemma Dil.ext {o : Pts L} {σ τ : Dil o} (h : ∀ x : AffPt o, σ x = τ x) : σ = τ :=
  DFunLike.ext σ τ h
private instance instGroupDilatation (o : Pts L) : Group (Dil o) where
  one := ⟨Equiv.refl _, fun _ ↦ rfl⟩
  mul σ τ := ⟨τ.toEquiv.trans σ.toEquiv, fun h ↦
    (σ.map_dir (τ.toEquiv.injective.ne h)).trans (τ.map_dir h)⟩
  inv σ := ⟨σ.toEquiv.symm, fun {x y} h ↦ by
    have h' := σ.toEquiv.symm.injective.ne h; have hσ := σ.map_dir h'; have heq : aDir
      (σ.toEquiv.injective.ne h') = aDir h :=
      (by ext : 2; simp only [aDir_val, σ.toEquiv.apply_symm_apply])
    exact hσ.symm.trans heq⟩
  mul_assoc _ _ _ := Dil.ext fun _ ↦ rfl; one_mul _ := Dil.ext fun _ ↦ rfl
  mul_one _ := Dil.ext fun _ ↦ rfl; inv_mul_cancel σ := Dil.ext fun x ↦ σ.toEquiv.symm_apply_apply x
private lemma Dil.mul_apply {o : Pts L} (σ τ : Dil o) (x : AffPt o) : (σ * τ) x = σ (τ x) := rfl
private lemma Dil.app_inv {o : Pts L} (σ : Dil o) (x : AffPt o) : σ (σ⁻¹ x) = x :=
  σ.toEquiv.apply_symm_apply x
private lemma Dil.inv_app {o : Pts L} (σ : Dil o) (x : AffPt o) : σ⁻¹ (σ x) = x :=
  σ.toEquiv.symm_apply_apply x
private lemma Dil.map_pLine {o : Pts L} (σ : Dil o) {x y : AffPt o} {d : DirPt o} (hy : y ∈ pLine x
  d) : σ y ∈ pLine (σ x) d := (eq_or_ne x y).elim (fun h ↦ h ▸ pLine_self (σ x) d) fun hxy ↦
  (pLine_iff (σ.toEquiv.injective.ne hxy)).mpr ((σ.map_dir hxy).trans ((pLine_iff hxy).mp hy))
private lemma exists_perspDil (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L))
    {o u : Pts L} {p q : AffPt o} (hup : p.val ≠ u) (huq : q.val ≠ u) (hpq : p ≠ q)
    (hqr_u : q.val.val ≤ u.val ⊔ p.val.val) : ∃ σ : Dil o, σ p = q ∧
    (∀ x : AffPt o, (σ x).val.val ≤ u.val ⊔ x.val.val) ∧ (∀ x : AffPt o, σ x = x ↔ x.val = u) := by
  classical
  have hp_ray' : p.val.val ≤ u.val ⊔ q.val.val := (ray_eq_of_le hup huq hqr_u).symm ▸ le_sup_right
  obtain ⟨r₀, hr₀_not⟩ := aff_not_le_ht3 hirr hht (o := o) (ht_sup3_le u p.val p.val)
  have hr₀ : ¬ r₀.val.val ≤ u.val ⊔ p.val.val := fun h ↦ hr₀_not (h.trans le_sup_left)
  let s₀ := pImg hup huq hqr_u r₀ hr₀; have hur₀ : r₀.val ≠ u := fun h ↦ hr₀ (h ▸ le_sup_left)
  have hus₀ := pImg_ne_u hup huq hqr_u r₀ hr₀; have hs₀r := pImg_ray hup huq hqr_u r₀ hr₀
  have hr₀s₀ := pImg_ne_self hup huq hpq hqr_u r₀ hr₀
  have hr₀_ray' : r₀.val.val ≤ u.val ⊔ s₀.val.val :=
    le_sup_right.trans (ray_eq_of_le hur₀ hus₀ hs₀r).symm.le
  have nr₀_p : ∀ {x : AffPt o}, x.val ≠ u → x.val.val ≤ u.val ⊔ p.val.val →
      ¬ x.val.val ≤ u.val ⊔ r₀.val.val := fun {x} hxu hx hxr ↦ hr₀ <| le_sup_right.trans
    ((ray_eq_of_le hur₀ hxu hxr).symm.trans (ray_eq_of_le hup hxu hx)).le
  have ns₀_q : ∀ {y : AffPt o}, y.val ≠ u → y.val.val ≤ u.val ⊔ q.val.val →
      ¬ y.val.val ≤ u.val ⊔ s₀.val.val := fun {y} hyu hy hys ↦ pImg_not_ray hup huq hqr_u r₀ hr₀ <|
    le_sup_right.trans ((ray_eq_of_le hus₀ hyu hys).symm.trans (ray_eq_of_le huq hyu hy)).le
  let mkMap {a b c d : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u)
      (hb : b.val.val ≤ u.val ⊔ a.val.val) (huc : c.val ≠ u) (hud : d.val ≠ u)
      (hd : d.val.val ≤ u.val ⊔ c.val.val) (hnot : ∀ {x : AffPt o}, x.val ≠ u →
        x.val.val ≤ u.val ⊔ a.val.val → ¬ x.val.val ≤ u.val ⊔ c.val.val) (x : AffPt o) : AffPt o :=
    if hxu : x.val = u then x else if hx : x.val.val ≤ u.val ⊔ a.val.val then
      pImg huc hud hd x (hnot hxu hx) else pImg hua hub hb x hx
  have hmk_inv : ∀ {a b c d : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u)
      (hb : b.val.val ≤ u.val ⊔ a.val.val) (ha' : a.val.val ≤ u.val ⊔ b.val.val) (huc : c.val ≠ u)
      (hud : d.val ≠ u) (hd : d.val.val ≤ u.val ⊔ c.val.val) (hc' : c.val.val ≤ u.val ⊔ d.val.val)
      (hna : ∀ {x : AffPt o}, x.val ≠ u → x.val.val ≤ u.val ⊔ a.val.val →
        ¬ x.val.val ≤ u.val ⊔ c.val.val) (hnb : ∀ {y : AffPt o}, y.val ≠ u →
        y.val.val ≤ u.val ⊔ b.val.val → ¬ y.val.val ≤ u.val ⊔ d.val.val) (x : AffPt o),
      mkMap hub hua ha' hud huc hc' hnb (mkMap hua hub hb huc hud hd hna x) = x :=
    fun {a b c d} hua hub hb ha' huc hud hd hc' hna hnb x ↦ by
      by_cases hxu : x.val = u; · simp only [mkMap, hxu, ↓reduceDIte]
      by_cases hx : x.val.val ≤ u.val ⊔ a.val.val
      · have hxc := hna hxu hx; have hfy_b : (pImg huc hud hd x hxc).val.val ≤ u.val ⊔ b.val.val :=
          (pImg_ray huc hud hd x hxc).trans ((ray_eq_of_le hua hxu hx).le.trans
          (ray_eq_of_le hua hub hb).symm.le); simp only [mkMap, hxu, hx, pImg_ne_u huc hud hd x hxc,
          hfy_b, ↓reduceDIte]; exact pImg_symm huc hud hd x hxc
      · simp only [mkMap, hxu, hx, pImg_ne_u hua hub hb x hx, pImg_not_ray hua hub hb x hx,
          ↓reduceDIte]; exact pImg_symm hua hub hb x hx
  let f : AffPt o → AffPt o := mkMap hup huq hqr_u hur₀ hus₀ hs₀r nr₀_p
  let g : AffPt o → AffPt o := mkMap huq hup hp_ray' hus₀ hur₀ hr₀_ray' ns₀_q
  have hf_ray : ∀ x : AffPt o, (f x).val.val ≤ u.val ⊔ x.val.val := fun x ↦ by
    dsimp only [f, mkMap]; split_ifs with hxu hx
    exacts [le_sup_right, pImg_ray hur₀ hus₀ hs₀r x _, pImg_ray hup huq hqr_u x hx]
  have hf_fix : ∀ x : AffPt o, f x = x ↔ x.val = u := fun x ↦ by
    refine ⟨fun hfx ↦ ?_, fun hxu ↦ by simp only [f, mkMap, hxu, ↓reduceDIte]⟩
    by_contra hxu; simp only [f, mkMap, hxu, ↓reduceDIte] at hfx; split_ifs at hfx with hx
    exacts [pImg_ne_self hur₀ hus₀ hr₀s₀ hs₀r x _ hfx.symm,
      pImg_ne_self hup huq hpq hqr_u x hx hfx.symm]
  let e : AffPt o ≃ AffPt o := ⟨f, g, hmk_inv hup huq hqr_u hp_ray' hur₀ hus₀ hs₀r hr₀_ray' nr₀_p
    ns₀_q, hmk_inv huq hup hp_ray' hqr_u hus₀ hur₀ hr₀_ray' hs₀r ns₀_q nr₀_p⟩
  have hf_eq_r₀ : ∀ {x : AffPt o} (hx : ¬ x.val.val ≤ u.val ⊔ r₀.val.val),
      f x = pImg hur₀ hus₀ hs₀r x hx := fun {x} hx ↦ by
    have hxu : x.val ≠ u := fun h ↦ hx (h ▸ le_sup_left)
    simp only [f, mkMap, hxu, ↓reduceDIte]; split_ifs with hxp
    exacts [rfl, (pImg_indep hirr hht hup huq hpq hqr_u hr₀ hxp hx).symm]
  obtain ⟨r₁, hr₁_not⟩ := aff_not_le_ht3 hirr hht (o := o) (ht_sup3_le u p.val r₀.val)
  have hr₁_p : ¬ r₁.val.val ≤ u.val ⊔ p.val.val := fun h ↦ hr₁_not (h.trans le_sup_left)
  have hr₁_r₀ : ¬ r₁.val.val ≤ u.val ⊔ r₀.val.val := fun h ↦ hr₁_not (h.trans (sup_le
    (le_sup_left.trans le_sup_left) le_sup_right)); let s₁ := pImg hup huq hqr_u r₁ hr₁_p
  have hur₁ : r₁.val ≠ u := fun h ↦ hr₁_p (h ▸ le_sup_left)
  have hus₁ := pImg_ne_u hup huq hqr_u r₁ hr₁_p; have hs₁r := pImg_ray hup huq hqr_u r₁ hr₁_p
  have hr₁s₁ := pImg_ne_self hup huq hpq hqr_u r₁ hr₁_p
  have hs₁_eq_r₀ : s₁ = pImg hur₀ hus₀ hs₀r r₁ hr₁_r₀ :=
    (pImg_indep hirr hht hup huq hpq hqr_u hr₀ hr₁_p hr₁_r₀).symm
  have hf_eq_r₁ : ∀ {x : AffPt o} (hx : ¬ x.val.val ≤ u.val ⊔ r₁.val.val),
      f x = pImg hur₁ hus₁ hs₁r x hx := fun {x} hx ↦ by
    by_cases hxp : ¬ x.val.val ≤ u.val ⊔ p.val.val
    · have hxu : x.val ≠ u := fun h ↦ hxp (h ▸ le_sup_left)
      have hfx : f x = pImg hup huq hqr_u x hxp := by simp only [f, mkMap, hxu, hxp, ↓reduceDIte]
      exact hfx.trans (pImg_indep hirr hht hup huq hpq hqr_u hr₁_p hxp hx).symm
    · push Not at hxp; have hxu : x.val ≠ u := fun h ↦ hx (h ▸ le_sup_left)
      have hxr₀ := nr₀_p hxu hxp; rw [hf_eq_r₀ hxr₀, pImg_eq_iff]
      have hrx : r₁ ≠ x := fun h ↦ hx (h ▸ le_sup_right)
      obtain ⟨hne', hdir⟩ := pImg_dir_eq hirr hht hur₀ hus₀ hr₀s₀ hs₀r hr₁_r₀ hxr₀ hrx
      exact ⟨pImg_ray hur₀ hus₀ hs₀r x hxr₀,
        by change _ ∈ pLine s₁ _; rw [hs₁_eq_r₀]; exact (pLine_iff hne').mpr hdir⟩
  have hmap_dir : ∀ {x y : AffPt o} (hxy : x ≠ y), aDir (e.injective.ne hxy) = aDir hxy := by
    intro x y hxy
    by_cases hxu : x.val = u
    · have hfx : e x = x := (hf_fix x).mpr hxu; exact (pLine_iff (e.injective.ne hxy)).mp
        (by rw [hfx]; exact pLine_of_le hxy (hxu.symm ▸ hf_ray y))
    by_cases hyu : y.val = u
    · rw [← aDir_symm (e.injective.ne hxy), ← aDir_symm hxy]
      have hfy : e y = y := (hf_fix y).mpr hyu; exact (pLine_iff (e.injective.ne hxy).symm).mp
        (by rw [hfy]; exact pLine_of_le hxy.symm (hyu.symm ▸ hf_ray x))
    have nr₁_sub : ∀ {z : AffPt o}, z.val ≠ u → z.val.val ≤ u.val ⊔ p.val.val ⊔ r₀.val.val →
        ¬ z.val.val ≤ u.val ⊔ r₁.val.val := fun {z} hzu hz hzr₁ ↦ hr₁_not <| le_sup_right.trans
      ((ray_eq_of_le hur₁ hzu hzr₁).symm.le.trans (sup_le (le_sup_left.trans le_sup_left) hz))
    have hdir_via : ∀ {a b : AffPt o} (hua : a.val ≠ u) (hub : b.val ≠ u) (hab : a ≠ b)
        (hb : b.val.val ≤ u.val ⊔ a.val.val) {z₁ z₂ : AffPt o} (hz₁₂ : z₁ ≠ z₂)
        (hz₁ : ¬ z₁.val.val ≤ u.val ⊔ a.val.val) (hz₂ : ¬ z₂.val.val ≤ u.val ⊔ a.val.val),
        e z₁ = pImg hua hub hb z₁ hz₁ → e z₂ = pImg hua hub hb z₂ hz₂ →
        aDir (e.injective.ne hz₁₂) = aDir hz₁₂ :=
      fun {_ _} hua hub hab hb {_ _} hz₁₂ hz₁ hz₂ hfz₁ hfz₂ ↦ by
        obtain ⟨hne', hd⟩ := pImg_dir_eq hirr hht hua hub hab hb hz₁ hz₂ hz₁₂
        exact (show aDir (e.injective.ne hz₁₂) = aDir hne' by
          ext : 2; simp only [aDir_val, hfz₁, hfz₂]).trans hd
    by_cases hxp : ¬ x.val.val ≤ u.val ⊔ p.val.val
    · by_cases hyp : ¬ y.val.val ≤ u.val ⊔ p.val.val
      · exact hdir_via hup huq hpq hqr_u hxy hxp hyp
          (by change f x = _; simp only [f, mkMap, hxu, hxp, ↓reduceDIte])
          (by change f y = _; simp only [f, mkMap, hyu, hyp, ↓reduceDIte])
      · push Not at hyp
        by_cases hxr₀ : ¬ x.val.val ≤ u.val ⊔ r₀.val.val
        · have hyr₀ := nr₀_p hyu hyp
          exact hdir_via hur₀ hus₀ hr₀s₀ hs₀r hxy hxr₀ hyr₀ (hf_eq_r₀ hxr₀) (hf_eq_r₀ hyr₀)
        · push Not at hxr₀; have hxr₁ := nr₁_sub hxu (hxr₀.trans (sup_le (le_sup_left.trans
            le_sup_left) le_sup_right)); have hyr₁ := nr₁_sub hyu (hyp.trans le_sup_left)
          exact hdir_via hur₁ hus₁ hr₁s₁ hs₁r hxy hxr₁ hyr₁ (hf_eq_r₁ hxr₁) (hf_eq_r₁ hyr₁)
    · push Not at hxp; have hxr₀ := nr₀_p hxu hxp
      by_cases hyr₀ : ¬ y.val.val ≤ u.val ⊔ r₀.val.val
      · exact hdir_via hur₀ hus₀ hr₀s₀ hs₀r hxy hxr₀ hyr₀ (hf_eq_r₀ hxr₀) (hf_eq_r₀ hyr₀)
      · push Not at hyr₀; have hxr₁ := nr₁_sub hxu (hxp.trans le_sup_left)
        have hyr₁ := nr₁_sub hyu (hyr₀.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
        exact hdir_via hur₁ hus₁ hr₁s₁ hs₁r hxy hxr₁ hyr₁ (hf_eq_r₁ hxr₁) (hf_eq_r₁ hyr₁)
  refine ⟨⟨e, hmap_dir⟩, ?_, hf_ray, hf_fix⟩; change f p = q
  rw [hf_eq_r₀ (nr₀_p hup le_sup_right)]; symm; rw [pImg_eq_iff]
  have hr₀p : r₀ ≠ p := fun h ↦ hr₀ (h ▸ le_sup_right)
  exact ⟨hqr_u, by rw [aDir_symm hr₀p.symm]; exact pLine_comm.mp (pImg_par hup huq hqr_u r₀ hr₀)⟩
private def IsTrans {o : Pts L} (τ : Dil o) : Prop := τ = 1 ∨ ∀ x : AffPt o, τ x ≠ x
private def HasTrace {o : Pts L} (τ : Dil o) (d : DirPt o) : Prop := ∀ x : AffPt o, τ x ∈ pLine x d
private lemma hasTrace_one {o : Pts L} (d : DirPt o) : HasTrace (1 : Dil o) d := (pLine_self · d)
private lemma HasTrace.eq_one_of_ne_dir {o : Pts L} {τ : Dil o} {d₁ d₂ : DirPt o}
    (h₁ : HasTrace τ d₁) (h₂ : HasTrace τ d₂) (hd : d₁ ≠ d₂) : τ = 1 :=
  Dil.ext fun x ↦ eq_pLine2 hd (h₁ x) (h₂ x) (pLine_self x d₁) (pLine_self x d₂)
private lemma HasTrace.mul {o : Pts L} {σ τ : Dil o} {d : DirPt o} (hσ : HasTrace σ d)
    (hτ : HasTrace τ d) : HasTrace (σ * τ) d := fun x ↦ pLine_eq (hτ x) ▸ hσ (τ x)
private lemma HasTrace.inv {o : Pts L} {τ : Dil o} {d : DirPt o} (hτ : HasTrace τ d) :
    HasTrace τ⁻¹ d := fun x ↦ pLine_comm.mp (by simpa only [Dil.app_inv] using hτ (τ⁻¹ x))
private lemma HasTrace.conj {o : Pts L} (σ : Dil o) {τ : Dil o} {d : DirPt o} (hτ : HasTrace τ d) :
    HasTrace (σ * τ * σ⁻¹) d := fun x ↦ by
  simpa only [Dil.mul_apply, Dil.app_inv] using σ.map_pLine (hτ (σ⁻¹ x))
private lemma exists_trans (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o : Pts L}
    (p q : AffPt o) : ∃ τ : Dil o, IsTrans τ ∧ τ p = q := by
  rcases eq_or_ne p q with rfl | hpq; · exact ⟨1, Or.inl rfl, rfl⟩
  let d := aDir hpq; obtain ⟨τ, hτp, _, hfix⟩ := exists_perspDil hirr hht (aff_ne_dir p d)
    (aff_ne_dir q d) hpq (sup_comm p.val.val d.val.val ▸ (pLine_iff hpq).mpr rfl)
  exact ⟨τ, Or.inr fun x hx ↦ aff_ne_dir x d ((hfix x).mp hx), hτp⟩
private lemma exists_homothety (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L))
    {o : Pts L} {p q : AffPt o} (hp : oPt o ≠ p) (hq : oPt o ≠ q) (hd : aDir hp = aDir hq) :
    ∃ σ : Dil o, σ (oPt o) = oPt o ∧ σ p = q := by
  rcases eq_or_ne p q with rfl | hpq; · exact ⟨1, rfl, rfl⟩
  have hqr_u : q.val.val ≤ o.val ⊔ p.val.val :=
    (sup_aDir hp).symm ▸ ((pLine_iff hq).mpr hd.symm : q ∈ pLine (oPt o) (aDir hp))
  obtain ⟨σ, hσp, _, hfix⟩ := exists_perspDil hirr hht (ne_v hp.symm) (ne_v hq.symm) hpq hqr_u
  exact ⟨σ, (hfix (oPt o)).mpr rfl, hσp⟩
private lemma trace_of_ne {o : Pts L} {τ : Dil o} (hτ : IsTrans τ) {p : AffPt o} (hp : p ≠ τ p) :
    HasTrace τ (aDir hp) := by
  have hfp : ∀ z : AffPt o, τ z ≠ z := hτ.resolve_left fun h1 ↦ hp (by rw [h1]; rfl)
  let d := aDir hp; intro q
  by_cases hq : q ∈ pLine p d
  · rw [pLine_eq hq, ← pLine_eq ((pLine_iff hp).mpr rfl)]; exact τ.map_pLine hq
  · have hpq : p ≠ q := fun h ↦ hq (h ▸ pLine_self p d); have hqτq : q ≠ τ q := (hfp q).symm
    let d' := aDir hqτq; by_contra hnot; have hdd' : d ≠ d' := fun heq ↦ hnot ((pLine_iff hqτq).mpr
      heq.symm); let P := p.val.val ⊔ d.val.val ⊔ q.val.val
    have hP_ht := (ht_sup3_le p.val d.val q.val).trans_lt (WithTop.coe_lt_top 3)
    have hrP := rk_sup3 (aff_ne_dir p d) hq; let l₁ := p.val.val ⊔ d.val.val
    let l₂ := q.val.val ⊔ (τ q).val.val; have hτq_P : (τ q).val.val ≤ P :=
      (τ.map_pLine ((pLine_iff hpq).mpr rfl)).trans (sup_le (((pLine_iff hp).mpr rfl).trans
        le_sup_left) (inf_le_left.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)))
    have hl_ne : l₁ ≠ l₂ := fun heq ↦ hq (le_sup_left.trans heq.symm.le)
    have hat := atom_inf_plane hP_ht hrP le_sup_left (sup_le le_sup_right hτq_P)
      (rk_sup2 (aff_ne_dir p d)) (rk_sup2 (ne_v hqτq)) hl_ne
    by_cases hw_compl : l₁ ⊓ l₂ ≤ o.valᶜ
    · have h1 : l₁ ⊓ l₂ = d.val.val := (d.val.isAtom.le_iff_eq hat.1).mp
        ((le_inf (inf_le_left : l₁ ⊓ l₂ ≤ l₁) hw_compl).trans (sup_dir_inf p d).le)
      have h2 : l₁ ⊓ l₂ = d'.val.val := (d'.val.isAtom.le_iff_eq hat.1).mp (le_inf inf_le_right
        hw_compl); exact hdd' (Subtype.ext (AtomOrthoset.ext (h1.symm.trans h2)))
    · let r : AffPt o := ⟨⟨l₁ ⊓ l₂, hat⟩, hw_compl⟩; have hr₁ : r ∈ pLine p d := inf_le_left
      have hr₂ : r ∈ pLine q d' := pLine_of_le hqτq inf_le_right
      have hτr₁ : τ r ∈ pLine p d := by
        rw [← pLine_eq ((pLine_iff hp).mpr rfl)]; exact τ.map_pLine hr₁
      have hτr₂ : τ r ∈ pLine q d' := by
        rw [← pLine_eq ((pLine_iff hqτq).mpr rfl)]; exact τ.map_pLine hr₂
      exact hfp r (eq_pLine2 hdd' hτr₁ hτr₂ hr₁ hr₂)
private lemma dil_eq_one_fix2 (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L))
  {o : Pts L} {σ : Dil o} {p q : AffPt o} (hpq : p ≠ q) (hp : σ p = p) (hq : σ q = q) : σ = 1 := by
  have hfix_off : ∀ {a b x : AffPt o} (hab : a ≠ b), σ a = a → σ b = b →
      x ∉ pLine a (aDir hab) → σ x = x := fun {a b x} hab ha hb hx ↦ by
    have hax : a ≠ x := fun h ↦ hx (h ▸ pLine_self a _)
    have hbx : b ≠ x := fun h ↦ hx (h ▸ (pLine_iff hab).mpr rfl)
    have hd_ne : aDir hax ≠ aDir hbx := fun heq ↦ hx <| by
      have hxa : a ∈ pLine x (aDir hax) := pLine_comm.mp ((pLine_iff hax).mpr rfl)
      have hb_a : b ∈ pLine a (aDir hax) :=
        pLine_eq hxa ▸ pLine_comm.mp ((pLine_iff hbx).mpr heq.symm)
      exact (pLine_iff hax).mpr ((pLine_iff hab).mp hb_a).symm
    have hσx₁ : σ x ∈ pLine a (aDir hax) := by
      simpa only [ha] using σ.map_pLine ((pLine_iff hax).mpr rfl)
    have hσx₂ : σ x ∈ pLine b (aDir hbx) := by
      simpa only [hb] using σ.map_pLine ((pLine_iff hbx).mpr rfl)
    exact eq_pLine2 hd_ne hσx₁ hσx₂ ((pLine_iff hax).mpr rfl) ((pLine_iff hbx).mpr rfl)
  apply Dil.ext; intro x; change σ x = x
  by_cases hx : x ∉ pLine p (aDir hpq); · exact hfix_off hpq hp hq hx
  push Not at hx; rcases eq_or_ne x p with rfl | hxp; · exact hp
  obtain ⟨r, hr_not⟩ := aff_not_le_ht3 hirr hht (o := o) (ht_sup3_le p.val (aDir hpq).val p.val)
  have hr : r ∉ pLine p (aDir hpq) := fun h ↦ hr_not (h.trans le_sup_left)
  have hpr : p ≠ r := fun h ↦ hr (h ▸ pLine_self p _)
  have hx_pr : x ∉ pLine p (aDir hpr) := fun hmem ↦ hr <| (pLine_iff hpr).mpr <|
    ((pLine_iff hxp.symm).mp hmem).symm.trans ((pLine_iff hxp.symm).mp hx)
  exact hfix_off hpr hp (hfix_off hpq hp hq hr) hx_pr
private lemma isTrans_mul (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o : Pts L}
    {τ₁ τ₂ : Dil o} (h₁ : IsTrans τ₁) (h₂ : IsTrans τ₂) : IsTrans (τ₁ * τ₂) := by
  rcases h₁ with rfl | hfp₁; · rw [one_mul]; exact h₂
  rcases h₂ with rfl | hfp₂; · rw [mul_one]; exact Or.inr hfp₁
  by_cases hfix : ∃ p₀ : AffPt o, (τ₁ * τ₂) p₀ = p₀
  · left; obtain ⟨p₀, hp₀⟩ := hfix; have hp₀_eq : τ₁ (τ₂ p₀) = p₀ := hp₀
    have hpq : p₀ ≠ τ₂ p₀ := (hfp₂ p₀).symm; have hd₂ := trace_of_ne (Or.inr hfp₂) hpq
    have hqp : τ₂ p₀ ≠ τ₁ (τ₂ p₀) := by rw [hp₀_eq]; exact hpq.symm
    have hd_eq : aDir hqp = aDir hpq := (show aDir hqp = aDir hpq.symm by
      ext : 2; change ((τ₂ p₀).val.val ⊔ (τ₁ (τ₂ p₀)).val.val) ⊓ o.valᶜ = _; rw [hp₀_eq]; rfl
      ).trans (aDir_symm hpq)
    have hd₁₂ : HasTrace (τ₁ * τ₂) (aDir hpq) :=
      (hd_eq ▸ trace_of_ne (Or.inr hfp₁) hqp).mul hd₂
    obtain ⟨r, hr_not⟩ := aff_not_le_ht3 hirr hht (o := o) (ht_sup3_le p₀.val (aDir hpq).val p₀.val)
    have hr_par : r ∉ pLine p₀ (aDir hpq) := fun h ↦ hr_not (h.trans le_sup_left)
    have hpr : p₀ ≠ r := fun h ↦ hr_par (h ▸ pLine_self p₀ _)
    have hd_ne : aDir hpr ≠ aDir hpq := fun heq ↦ hr_par ((pLine_iff hpr).mpr heq)
    have hmap_r : (τ₁ * τ₂) r ∈ pLine p₀ (aDir hpr) := by
      simpa only [hp₀] using (τ₁ * τ₂).map_pLine ((pLine_iff hpr).mpr rfl)
    exact dil_eq_one_fix2 hirr hht hpr hp₀ <|
      eq_pLine2 hd_ne hmap_r (hd₁₂ r) ((pLine_iff hpr).mpr rfl) (pLine_self r _)
  · right; push Not at hfix; exact hfix
private lemma isTrans_inv {o : Pts L} {τ : Dil o} (hτ : IsTrans τ) : IsTrans τ⁻¹ := hτ.imp
  (fun h ↦ by simp [h]) fun f x h ↦ f x (by simpa only [Dil.app_inv] using (congrArg τ h).symm)
private lemma isTrans_conj {o : Pts L} (σ : Dil o) {τ : Dil o} (hτ : IsTrans τ) :
    IsTrans (σ * τ * σ⁻¹) := hτ.imp (fun h ↦ by simp [h]) fun hfp x hx ↦ hfp (σ⁻¹ x)
  (EquivLike.injective σ (by simpa only [Dil.mul_apply, Dil.app_inv] using hx))
private lemma teq_of_apply (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o : Pts L}
    {τ₁ τ₂ : Dil o} (h₁ : IsTrans τ₁) (h₂ : IsTrans τ₂) {x : AffPt o} (hx : τ₁ x = τ₂ x) :
    τ₁ = τ₂ := (isTrans_mul hirr hht (isTrans_inv h₂) h₁).elim (fun h ↦ (inv_mul_eq_one.mp h).symm)
  fun hfp ↦ False.elim (hfp x (by rw [Dil.mul_apply, hx, Dil.inv_app]))
private lemma tcomm_ne_dir {o : Pts L} {τ₁ τ₂ : Dil o} {d₁ d₂ : DirPt o} (hd₁ : HasTrace τ₁ d₁)
    (hd₂ : HasTrace τ₂ d₂) (hne : d₁ ≠ d₂) : τ₁ * τ₂ = τ₂ * τ₁ := by
  let c := τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹
  have hc₁ : HasTrace c d₁ := (show c = τ₁ * (τ₂ * τ₁⁻¹ * τ₂⁻¹) by dsimp only [c]; group) ▸
    hd₁.mul (hd₁.inv.conj τ₂)
  exact mul_inv_eq_one.mp <| (show (τ₁ * τ₂) * (τ₂ * τ₁)⁻¹ = c by dsimp only [c]; group).symm ▸
    hc₁.eq_one_of_ne_dir ((hd₂.conj τ₁).mul hd₂.inv) hne
private lemma exists_dir_ne (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o : Pts L}
    (d₀ : DirPt o) : ∃ d₁ : DirPt o, d₁ ≠ d₀ := by
  obtain ⟨r, hr⟩ := aff_not_le_ht3 hirr hht (o := o) (ht_sup3_le o d₀.val o)
  have hor : oPt o ≠ r := fun h ↦ hr ((h ▸ le_sup_left : r.val.val ≤ o.val ⊔ d₀.val.val).trans
    le_sup_left)
  exact ⟨aDir hor, fun heq ↦ hr (((pLine_iff hor).mpr heq).trans le_sup_left)⟩
private lemma exists_trace (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o : Pts L}
    {τ : Dil o} (hτ : IsTrans τ) : ∃ d : DirPt o, HasTrace τ d := by
  rcases hτ with rfl | hfp
  · obtain ⟨r, hr⟩ := aff_not_le_ht3 hirr hht (o := o) (ht_sup3_le o o o)
    have hor : oPt o ≠ r := fun h ↦ hr ((h ▸ le_sup_left : r.val.val ≤ o.val ⊔ o.val).trans
      le_sup_left); exact ⟨aDir hor, hasTrace_one _⟩
  · exact ⟨aDir (hfp (oPt o)).symm, trace_of_ne (Or.inr hfp) (hfp (oPt o)).symm⟩
private lemma trans_comm (hirr : IsProductIrreducible L) (hht : 4 ≤ height (⊤ : L)) {o : Pts L}
    {τ₁ τ₂ : Dil o} (h₁ : IsTrans τ₁) (h₂ : IsTrans τ₂) : τ₁ * τ₂ = τ₂ * τ₁ := by
  obtain ⟨d₁, hd₁⟩ := exists_trace hirr hht h₁; obtain ⟨d₂, hd₂⟩ := exists_trace hirr hht h₂
  by_cases hne : d₁ ≠ d₂; · exact tcomm_ne_dir hd₁ hd₂ hne
  push Not at hne; subst hne; obtain ⟨d', hd'⟩ := exists_dir_ne hirr hht d₁
  obtain ⟨y, hy_mem, hy_ne⟩ := exists_pLine_ne hirr hht (oPt o) d'
  obtain ⟨σ, hσ, hσo⟩ := exists_trans hirr hht (oPt o) y
  have hσ_ne : σ ≠ 1 := fun h1 ↦ hy_ne (hσo.symm.trans (by rw [h1]; rfl))
  have hσ_dir : HasTrace σ d' := by
    have hop : oPt o ≠ σ (oPt o) := by rw [hσo]; exact hy_ne.symm
    have hd_eq : aDir hop = d' := (show aDir hop = aDir hy_ne.symm by
      ext : 2; change (o.val ⊔ (σ (oPt o)).val.val) ⊓ o.valᶜ = _; rw [hσo]; rfl).trans
      ((pLine_iff hy_ne.symm).mp hy_mem); exact hd_eq ▸ trace_of_ne hσ hop
  have hcomm₁ := tcomm_ne_dir hd₁ hσ_dir hd'.symm
  obtain ⟨d₃, hd₃⟩ := exists_trace hirr hht (isTrans_mul hirr hht h₂ hσ)
  have hd₃ne : d₁ ≠ d₃ := fun heq ↦ hσ_ne <| hσ_dir.eq_one_of_ne_dir
    ((show σ = τ₂⁻¹ * (τ₂ * σ) by group).symm ▸ hd₂.inv.mul (heq ▸ hd₃)) hd'
  have hcomm₂ := tcomm_ne_dir hd₁ hd₃ hd₃ne
  exact mul_right_cancel (b := σ) (((mul_assoc τ₁ τ₂ σ).trans (hcomm₂.trans ((mul_assoc τ₂ σ τ₁
    ).trans (congrArg (τ₂ * ·) hcomm₁.symm)))).trans (mul_assoc τ₂ τ₁ σ).symm)
end WithAC

/-! ### 4. Translation Module, Endomorphism Division Ring, and Projective Coordinatization -/
private structure AffBase (L : Type u) [CompleteOrthomodularLattice L] [IsACLattice L] where
  hirr : IsProductIrreducible L
  hht : 4 ≤ height (⊤ : L)
  o : Pts L
section WithCoord
variable {L : Type u} [CompleteOrthomodularLattice L] [IsACLattice L]
private structure TVec (C : AffBase L) : Type u where
  val : Dil C.o
  isTrans : IsTrans val
@[ext] private lemma TVec.ext {C : AffBase L} {τ₁ τ₂ : TVec C} (h : τ₁.val = τ₂.val) : τ₁ = τ₂ := by
  cases τ₁; cases τ₂; congr
private instance instZeroTransVec (C : AffBase L) : Zero (TVec C) := ⟨⟨1, Or.inl rfl⟩⟩
private instance instAddTransVec (C : AffBase L) : Add (TVec C) :=
  ⟨fun a b ↦ ⟨a.val * b.val, isTrans_mul C.hirr C.hht a.isTrans b.isTrans⟩⟩
private instance instNegTransVec (C : AffBase L) : Neg (TVec C) :=
  ⟨fun a ↦ ⟨a.val⁻¹, isTrans_inv a.isTrans⟩⟩
private instance instAddCommGroupTransVec (C : AffBase L) : AddCommGroup (TVec C) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := TVec.ext (mul_assoc _ _ _); zero_add _ := TVec.ext (one_mul _)
  add_zero _ := TVec.ext (mul_one _); neg_add_cancel _ := TVec.ext (inv_mul_cancel _)
  add_comm a b := TVec.ext (trans_comm C.hirr C.hht a.isTrans b.isTrans)
private def TVec.act {C : AffBase L} (τ : TVec C) (x : AffPt C.o) : AffPt C.o := τ.val x
private lemma TVec.eq_of_act_eq {C : AffBase L} {τ₁ τ₂ : TVec C} {x : AffPt C.o} (h : τ₁.act x =
    τ₂.act x) : τ₁ = τ₂ := TVec.ext (teq_of_apply C.hirr C.hht τ₁.isTrans τ₂.isTrans h)
private noncomputable def vEqv (C : AffBase L) : AffPt C.o ≃ TVec C where
  toFun x := ⟨(exists_trans C.hirr C.hht (oPt C.o) x).choose,
    (exists_trans C.hirr C.hht (oPt C.o) x).choose_spec.1⟩
  invFun τ := τ.act (oPt C.o)
  left_inv x := (exists_trans C.hirr C.hht (oPt C.o) x).choose_spec.2
  right_inv τ :=
    TVec.eq_of_act_eq (exists_trans C.hirr C.hht (oPt C.o) (τ.act (oPt C.o))).choose_spec.2
private lemma vEqv_orig {C : AffBase L} (x : AffPt C.o) : (vEqv C x).act (oPt C.o) = x :=
  (vEqv C).left_inv x
private lemma sub_vEqv {C : AffBase L} (x y : AffPt C.o) : (vEqv C y - vEqv C x).act x = y := by
  have h : (vEqv C y - vEqv C x).act ((vEqv C x).act (oPt C.o)) =
    (vEqv C y - vEqv C x + vEqv C x).act (oPt C.o) := rfl
  rw [vEqv_orig, sub_add_cancel, vEqv_orig] at h; exact h
private def VDir {C : AffBase L} (τ : TVec C) (d : DirPt C.o) : Prop := HasTrace τ.val d
private lemma vdir_zero {C : AffBase L} (d : DirPt C.o) : VDir (0 : TVec C) d := hasTrace_one d
private lemma VDir.add {C : AffBase L} {τ₁ τ₂ : TVec C} {d : DirPt C.o} (h₁ : VDir τ₁ d)
    (h₂ : VDir τ₂ d) : VDir (τ₁ + τ₂) d := h₁.mul h₂
private lemma VDir.neg {C : AffBase L} {τ : TVec C} {d : DirPt C.o} (h : VDir τ d) :
    VDir (-τ) d := h.inv
private lemma VDir.eq_zero_of_ne_dir {C : AffBase L} {τ : TVec C} {d₁ d₂ : DirPt C.o}
    (h₁ : VDir τ d₁) (h₂ : VDir τ d₂) (hd : d₁ ≠ d₂) : τ = 0 := TVec.ext (h₁.eq_one_of_ne_dir h₂ hd)
private lemma exists_vdir {C : AffBase L} (τ : TVec C) : ∃ d : DirPt C.o, VDir τ d :=
  exists_trace C.hirr C.hht τ.isTrans
private def dirOf {C : AffBase L} {τ : TVec C} (hτ : τ ≠ 0) : DirPt C.o :=
  aDir (show oPt C.o ≠ τ.act (oPt C.o) from fun h ↦ hτ (TVec.eq_of_act_eq h.symm))
private lemma vdir_dirOf {C : AffBase L} {τ : TVec C} (hτ : τ ≠ 0) : VDir τ (dirOf hτ) :=
  trace_of_ne τ.isTrans _
private lemma eq_dirOf {C : AffBase L} {τ : TVec C} (hτ : τ ≠ 0) {d : DirPt C.o} (hd : VDir τ d) :
    d = dirOf hτ := by by_contra hne; exact hτ (hd.eq_zero_of_ne_dir (vdir_dirOf hτ) hne)
private lemma vdir_sub_iff {C : AffBase L} {x z : AffPt C.o} {d : DirPt C.o} :
    VDir (vEqv C z - vEqv C x) d ↔ z ∈ pLine x d := by
  refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
  · have hx : (vEqv C z - vEqv C x).act x ∈ pLine x d := h x; rwa [sub_vEqv] at hx
  rcases eq_or_ne x z with rfl | hxz; · rw [sub_self]; exact vdir_zero d
  have hact : x ≠ (vEqv C z - vEqv C x).act x := by rw [sub_vEqv]; exact hxz
  have hd_eq : aDir hact = d :=
    (show aDir hact = aDir hxz by ext : 2; simp only [aDir_val, sub_vEqv]).trans
      ((pLine_iff hxz).mp hz)
  exact hd_eq ▸ trace_of_ne (vEqv C z - vEqv C x).isTrans hact
private structure TEnd (C : AffBase L) : Type u where
  hom : TVec C →+ TVec C
  map_trace : ∀ (τ : TVec C) (d : DirPt C.o), VDir τ d → VDir (hom τ) d
@[ext] private lemma TEnd.ext {C : AffBase L} {α β : TEnd C} (h : ∀ τ : TVec C, α.hom τ = β.hom τ) :
    α = β := by cases α; cases β; congr; exact AddMonoidHom.ext h
private instance instZeroTraceEnd (C : AffBase L) : Zero (TEnd C) := ⟨⟨0, fun _ d _ ↦ vdir_zero d⟩⟩
private instance instOneTraceEnd (C : AffBase L) : One (TEnd C) :=
  ⟨⟨AddMonoidHom.id _, fun _ _ h ↦ h⟩⟩
private instance instAddTraceEnd (C : AffBase L) : Add (TEnd C) :=
  ⟨fun α β ↦ ⟨α.hom + β.hom, fun τ d h ↦ (α.map_trace τ d h).add (β.map_trace τ d h)⟩⟩
private instance instNegTraceEnd (C : AffBase L) : Neg (TEnd C) :=
  ⟨fun α ↦ ⟨-α.hom, fun τ d h ↦ (α.map_trace τ d h).neg⟩⟩
private instance instMulTraceEnd (C : AffBase L) : Mul (TEnd C) :=
  ⟨fun α β ↦ ⟨β.hom.comp α.hom, fun τ d h ↦ β.map_trace _ d (α.map_trace τ d h)⟩⟩
private instance instAddCommGroupTraceEnd (C : AffBase L) : AddCommGroup (TEnd C) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := TEnd.ext fun _ ↦ add_assoc _ _ _; zero_add _ := TEnd.ext fun _ ↦ zero_add _
  add_zero _ := TEnd.ext fun _ ↦ add_zero _; neg_add_cancel _ := TEnd.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := TEnd.ext fun _ ↦ add_comm _ _
private instance instRingTraceEnd (C : AffBase L) : Ring (TEnd C) where
  mul_assoc _ _ _ := TEnd.ext fun _ ↦ rfl; one_mul _ := TEnd.ext fun _ ↦ rfl
  mul_one _ := TEnd.ext fun _ ↦ rfl; zero_mul a := TEnd.ext fun _ ↦ a.hom.map_zero
  mul_zero _ := TEnd.ext fun _ ↦ rfl; left_distrib _ _ _ := TEnd.ext fun _ ↦ rfl
  right_distrib a b c := TEnd.ext fun τ ↦ c.hom.map_add (a.hom τ) (b.hom τ)
private lemma ne_zero_tvec (C : AffBase L) : ∃ τ : TVec C, τ ≠ 0 := by
  obtain ⟨r, hr⟩ := aff_not_le_ht3 C.hirr C.hht (o := C.o) (ht_sup3_le C.o C.o C.o)
  exact ⟨vEqv C r, fun h0 ↦ hr <| (show r = oPt C.o by rw [← vEqv_orig r, h0]; rfl) ▸
    (le_sup_left.trans le_sup_left)⟩
private instance instNontrivialTraceEnd (C : AffBase L) : Nontrivial (TEnd C) := by
  obtain ⟨τ₀, hτ₀⟩ := ne_zero_tvec C
  exact ⟨⟨0, 1, fun h ↦ hτ₀ (congrArg (fun α : TEnd C ↦ α.hom τ₀) h).symm⟩⟩
private lemma tend_eq_zero {C : AffBase L} {α : TEnd C} {τ₀ : TVec C} (hτ₀ : τ₀ ≠ 0)
    (h0 : α.hom τ₀ = 0) : α = 0 := by
  let d₀ := dirOf hτ₀; have hd₀ : VDir τ₀ d₀ := vdir_dirOf hτ₀
  have hoff : ∀ τ : TVec C, ¬ VDir τ d₀ → α.hom τ = 0 := fun τ hnot ↦ by
    obtain ⟨d, hd⟩ := exists_vdir τ; have hd_ne : d ≠ d₀ := fun heq ↦ hnot (heq ▸ hd)
    obtain ⟨d', hd'⟩ := exists_vdir (τ₀ + τ)
    have hdd' : d ≠ d' := fun heq ↦ hd_ne <| eq_dirOf hτ₀ <| by
      subst heq; simpa only [add_neg_cancel_right] using hd'.add hd.neg
    have hα_d' : VDir (α.hom τ) d' :=
      (show α.hom (τ₀ + τ) = α.hom τ by rw [map_add, h0, zero_add]) ▸ α.map_trace (τ₀ + τ) d' hd'
    exact (α.map_trace τ d hd).eq_zero_of_ne_dir hα_d' hdd'
  apply TEnd.ext; intro τ; change α.hom τ = 0
  by_cases hτd₀ : VDir τ d₀
  · obtain ⟨d₁, hd₁⟩ := exists_dir_ne C.hirr C.hht d₀
    obtain ⟨y, hy_mem, hy_ne⟩ := exists_pLine_ne C.hirr C.hht (oPt C.o) d₁
    let σ := vEqv C y - vEqv C (oPt C.o); have hσ_d₁ : VDir σ d₁ := vdir_sub_iff.mpr hy_mem
    have hσ_ne : σ ≠ 0 := fun h ↦ hy_ne (by
      have hact := sub_vEqv (oPt C.o) y; change σ.act (oPt C.o) = y at hact; rw [h] at hact
      exact hact.symm)
    have hσ_not : ¬ VDir σ d₀ := fun h ↦ hσ_ne (hσ_d₁.eq_zero_of_ne_dir h hd₁)
    have hτσ_not : ¬ VDir (τ + σ) d₀ := fun h ↦ hσ_not
      (by simpa only [neg_add_cancel_left] using hτd₀.neg.add h)
    have h1 := hoff (τ + σ) hτσ_not; rw [map_add, hoff σ hσ_not, add_zero] at h1; exact h1
  · exact hoff τ hτd₀
private def conjTEnd {C : AffBase L} (σ : Dil C.o) : TEnd C where
  hom := ⟨⟨fun τ ↦ ⟨σ * τ.val * σ⁻¹, isTrans_conj σ τ.isTrans⟩,
    TVec.ext (by change σ * 1 * σ⁻¹ = 1; group)⟩, fun a b ↦ TVec.ext (by
      change σ * (a.val * b.val) * σ⁻¹ = (σ * a.val * σ⁻¹) * (σ * b.val * σ⁻¹); group)⟩
  map_trace τ _ hd := hd.conj σ
private lemma conjTraceEnd_apply_eq {C : AffBase L} {σ : Dil C.o} {τ₁ τ₂ : TVec C}
    (ho : σ (oPt C.o) = oPt C.o) (hp : σ (τ₁.act (oPt C.o)) = τ₂.act (oPt C.o)) :
    (conjTEnd σ).hom τ₁ = τ₂ := TVec.eq_of_act_eq (x := oPt C.o) <| by
  change (σ * τ₁.val * σ⁻¹) (oPt C.o) = τ₂.act (oPt C.o)
  rw [Dil.mul_apply, Dil.mul_apply, (congrArg (⇑σ⁻¹) ho).symm.trans (Dil.inv_app σ _)]; exact hp
private noncomputable instance instDivisionRingTraceEnd (C : AffBase L) : DivisionRing (TEnd C) :=
  DivisionRing.ofIsUnitOrEqZero fun α ↦ by
    by_cases hα : α = 0; · exact Or.inr hα
    left; obtain ⟨τ₀, hτ₀⟩ := ne_zero_tvec C
    have hατ₀ : α.hom τ₀ ≠ 0 := fun h0 ↦ hα (tend_eq_zero hτ₀ h0); let d₀ := dirOf hτ₀
    have hd_α : dirOf hατ₀ = d₀ := (eq_dirOf hατ₀ (α.map_trace τ₀ d₀ (vdir_dirOf hτ₀))).symm
    have hp : oPt C.o ≠ τ₀.act (oPt C.o) := fun h ↦ hτ₀ (TVec.eq_of_act_eq h.symm)
    have hq : oPt C.o ≠ (α.hom τ₀).act (oPt C.o) := fun h ↦ hατ₀ (TVec.eq_of_act_eq h.symm)
    obtain ⟨σ, hσo, hσp⟩ := exists_homothety C.hirr C.hht hp hq hd_α.symm
    have hconj_τ₀ : (conjTEnd σ).hom τ₀ = α.hom τ₀ := conjTraceEnd_apply_eq hσo hσp
    have hα_eq : α = conjTEnd σ := sub_eq_zero.mp <| tend_eq_zero hτ₀
      (by change α.hom τ₀ - _ = 0; simp [hconj_τ₀])
    refine ⟨⟨conjTEnd σ, conjTEnd σ⁻¹, ?_, ?_⟩, hα_eq.symm⟩
    · exact TEnd.ext fun τ ↦ TVec.ext (by change σ⁻¹ * (σ * τ.val * σ⁻¹) * σ⁻¹⁻¹ = τ.val; group)
    · exact TEnd.ext fun τ ↦ TVec.ext (by change σ * (σ⁻¹ * τ.val * σ⁻¹⁻¹) * σ⁻¹ = τ.val; group)
private instance instModuleTransVec (C : AffBase L) : Module (TEnd C)ᵐᵒᵖ (TVec C) where
  smul a τ := a.unop.hom τ; one_smul _ := rfl; mul_smul _ _ _ := rfl; smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _; add_smul _ _ _ := rfl; zero_smul _ := rfl
private lemma exists_scale {C : AffBase L} {d : DirPt C.o} {τ₁ τ₂ : TVec C} (h₁_ne : τ₁ ≠ 0)
    (h₁ : VDir τ₁ d) (h₂ : VDir τ₂ d) : ∃ α : TEnd C, op α • τ₁ = τ₂ := by
  rcases eq_or_ne τ₂ 0 with rfl | h₂_ne; · exact ⟨0, zero_smul _ τ₁⟩
  have hd₁ := eq_dirOf h₁_ne h₁; have hd₂ := eq_dirOf h₂_ne h₂
  have hp : oPt C.o ≠ τ₁.act (oPt C.o) := fun h ↦ h₁_ne (TVec.eq_of_act_eq h.symm)
  have hq : oPt C.o ≠ τ₂.act (oPt C.o) := fun h ↦ h₂_ne (TVec.eq_of_act_eq h.symm)
  obtain ⟨σ, hσo, hσp⟩ := exists_homothety C.hirr C.hht hp hq (hd₁.symm.trans hd₂)
  exact ⟨conjTEnd σ, conjTraceEnd_apply_eq hσo hσp⟩
private lemma dir_add_le_sup {C : AffBase L} {τ₁ τ₂ : TVec C} {d₁ d₂ d₃ : DirPt C.o}
    (h₁ : VDir τ₁ d₁) (h₂ : VDir τ₂ d₂) (hsum_ne : τ₁ + τ₂ ≠ 0) (h₃ : VDir (τ₁ + τ₂) d₃) :
    d₃.val.val ≤ d₁.val.val ⊔ d₂.val.val := by
  let x₁ := τ₂.act (oPt C.o); let x₂ := (τ₁ + τ₂).act (oPt C.o)
  have hx₂ : x₂.val.val ≤ C.o.val ⊔ (d₁.val.val ⊔ d₂.val.val) := (h₁ x₁).trans
    (sup_le ((h₂ (oPt C.o)).trans (sup_le le_sup_left (le_sup_right.trans le_sup_right)))
      (le_sup_left.trans le_sup_right))
  rw [eq_dirOf hsum_ne h₃]; change ((C.o.val ⊔ x₂.val.val) ⊓ C.o.valᶜ) ≤ d₁.val.val ⊔ d₂.val.val
  have hle := inf_le_inf_right C.o.valᶜ (sup_le le_sup_left hx₂)
  rwa [sup_inf_compl (sup_le d₁.property d₂.property)] at hle
private noncomputable def rVec {C : AffBase L} (d : DirPt C.o) : TVec C :=
  vEqv C (exists_pLine_ne C.hirr C.hht (oPt C.o) d).choose - vEqv C (oPt C.o)
private lemma rVec_dir {C : AffBase L} (d : DirPt C.o) : VDir (rVec d) d :=
  vdir_sub_iff.mpr (exists_pLine_ne C.hirr C.hht (oPt C.o) d).choose_spec.1
private lemma rVec_ne {C : AffBase L} (d : DirPt C.o) : rVec d ≠ 0 := fun h0 ↦ by
  have hy_ne := (exists_pLine_ne C.hirr C.hht (oPt C.o) d).choose_spec.2
  have hact := sub_vEqv (oPt C.o) (exists_pLine_ne C.hirr C.hht (oPt C.o) d).choose
  change (rVec d).act (oPt C.o) = _ at hact; rw [h0] at hact; exact hy_ne hact.symm
private abbrev CSpace (C : AffBase L) : Type u := TVec C × TEnd C
private noncomputable def cTo (C : AffBase L) (p : Pts L) :
    Projectivization (TEnd C)ᵐᵒᵖ (CSpace C) := by
  classical exact (if hd : p.val ≤ C.o.valᶜ then mk (TEnd C)ᵐᵒᵖ (rVec (C := C) ⟨p, hd⟩, 0)
    (fun h ↦ rVec_ne ⟨p, hd⟩ (congrArg Prod.fst h)) else mk (TEnd C)ᵐᵒᵖ (vEqv C ⟨p, hd⟩, 1)
    (fun h ↦ one_ne_zero (congrArg Prod.snd h)))
private noncomputable def cInv (C : AffBase L) (z : Projectivization (TEnd C)ᵐᵒᵖ (CSpace C)) :
    Pts L := by
  classical exact (if hc : z.rep.2 = 0 then (dirOf (show z.rep.1 ≠ 0 from fun h1 ↦ z.rep_ne_zero
    (Prod.ext h1 hc))).val else ((vEqv C).symm (op z.rep.2⁻¹ • z.rep.1)).val)
private lemma cTo_aff {C : AffBase L} (x : AffPt C.o) : cTo C x.val = mk (TEnd C)ᵐᵒᵖ (vEqv C x, 1)
    (fun h ↦ one_ne_zero (congrArg Prod.snd h)) := by classical simp [cTo, x.property]
private lemma cTo_dir {C : AffBase L} (d : DirPt C.o) : cTo C d.val = mk (TEnd C)ᵐᵒᵖ (rVec d, 0)
    (fun h ↦ rVec_ne d (congrArg Prod.fst h)) := by classical simp [cTo, d.property]
private lemma cInv_zero {C : AffBase L} {z : Projectivization (TEnd C)ᵐᵒᵖ (CSpace C)}
    (hc : z.rep.2 = 0) : cInv C z = (dirOf (show z.rep.1 ≠ 0 from fun h1 ↦ z.rep_ne_zero
    (Prod.ext h1 hc))).val := by classical simp [cInv, hc]
private lemma cInv_ne {C : AffBase L} {z : Projectivization (TEnd C)ᵐᵒᵖ (CSpace C)}
    (hc : z.rep.2 ≠ 0) : cInv C z = ((vEqv C).symm (op z.rep.2⁻¹ • z.rep.1)).val := by
  classical simp [cInv, hc]
private noncomputable def cEqv (C : AffBase L) :
    Pts L ≃ Projectivization (TEnd C)ᵐᵒᵖ (CSpace C) where
  toFun := cTo C; invFun := cInv C
  left_inv p := by
    by_cases hd : p.val ≤ C.o.valᶜ
    · let d : DirPt C.o := ⟨p, hd⟩; change cInv C (cTo C d.val) = d.val; rw [cTo_dir d]
      set q := mk (TEnd C)ᵐᵒᵖ (rVec d, (0 : TEnd C)) (fun h ↦ rVec_ne d (congrArg Prod.fst h))
      obtain ⟨u, hu⟩ := (mk_eq_mk_iff' (TEnd C)ᵐᵒᵖ _ _ _ _).mp q.mk_rep
      have hu2 : q.rep.2 = 0 := by
        have h := (congrArg Prod.snd hu).symm; rwa [Prod.smul_snd, smul_eq_mul_unop, zero_mul] at h
      rw [cInv_zero hu2]; have hu1 : q.rep.1 = op u.unop • rVec d := (congrArg Prod.fst hu).symm
      exact (congrArg Subtype.val (eq_dirOf _ (hu1 ▸ u.unop.map_trace _ _ (rVec_dir d)))).symm
    · let x : AffPt C.o := ⟨p, hd⟩; change cInv C (cTo C x.val) = x.val; rw [cTo_aff x]
      set q := mk (TEnd C)ᵐᵒᵖ (vEqv C x, (1 : TEnd C)) (fun h ↦ one_ne_zero (congrArg Prod.snd h))
      obtain ⟨u, hu⟩ := (mk_eq_mk_iff' (TEnd C)ᵐᵒᵖ _ _ _ _).mp q.mk_rep
      have hu_ne : u.unop ≠ 0 := fun h0 ↦ q.rep_ne_zero
        (by rw [← hu, show u = 0 from unop_injective h0, zero_smul])
      have hu2 : q.rep.2 = u.unop := by
        have h := (congrArg Prod.snd hu).symm; rwa [Prod.smul_snd, smul_eq_mul_unop, one_mul] at h
      have hc : q.rep.2 ≠ 0 := hu2 ▸ hu_ne; rw [cInv_ne hc]
      have hvec : op q.rep.2⁻¹ • q.rep.1 = vEqv C x := by
        have hu1 : q.rep.1 = op u.unop • vEqv C x := (congrArg Prod.fst hu).symm
        rw [hu1, hu2, ← mul_smul, ← op_mul, mul_inv_cancel₀ hu_ne, op_one, one_smul]
      rw [hvec, Equiv.symm_apply_apply]
  right_inv z := by
    by_cases hc : z.rep.2 = 0
    · have hτ : z.rep.1 ≠ 0 := fun h0 ↦ z.rep_ne_zero (Prod.ext h0 hc); let d := dirOf hτ
      rw [cInv_zero hc, cTo_dir d]; obtain ⟨α, hα⟩ := exists_scale hτ (vdir_dirOf hτ) (rVec_dir d)
      conv_rhs => rw [← z.mk_rep]
      refine (mk_eq_mk_iff' (TEnd C)ᵐᵒᵖ _ _ _ z.rep_ne_zero).mpr ⟨op α, Prod.ext
        (by simpa only [Prod.smul_fst] using hα) (by rw [Prod.smul_snd, hc, smul_zero])⟩
    · let x := (vEqv C).symm (op z.rep.2⁻¹ • z.rep.1); rw [cInv_ne hc, cTo_aff x]
      conv_rhs => rw [← z.mk_rep]
      refine (mk_eq_mk_iff' (TEnd C)ᵐᵒᵖ _ _ _ z.rep_ne_zero).mpr ⟨op z.rep.2⁻¹, Prod.ext
        (by simp only [Prod.smul_fst, x, Equiv.apply_symm_apply])
        (by simp only [Prod.smul_snd, smul_eq_mul_unop, unop_op, mul_inv_cancel₀ hc])⟩
private lemma mk_joinLine_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    mk K w hw ∈ joinLine (mk K u hu) (mk K v hv) ↔ ∃ a b : K, a • u + b • v = w := by
  rw [← Subspace.mem_submodule_iff _ hw, submodule_joinLine, submodule_mk, submodule_mk,
    Submodule.mem_sup]
  refine ⟨fun ⟨ua, hua, vb, hvb, hsum⟩ ↦ ?_, fun ⟨a, b, hsum⟩ ↦ ⟨a • u, Submodule.smul_mem _ a
    (Submodule.mem_span_singleton_self u), b • v, Submodule.smul_mem _ b
    (Submodule.mem_span_singleton_self v), hsum⟩⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hua
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hvb; exact ⟨a, b, hsum⟩
private lemma cEqv_aff {C : AffBase L} (x : AffPt C.o) : cEqv C x.val = mk (TEnd C)ᵐᵒᵖ (vEqv C x, 1)
    (fun h ↦ one_ne_zero (congrArg Prod.snd h)) := cTo_aff x
private lemma cEqv_dir {C : AffBase L} (d : DirPt C.o) : cEqv C d.val = mk (TEnd C)ᵐᵒᵖ (rVec d, 0)
    (fun h ↦ rVec_ne d (congrArg Prod.fst h)) := cTo_dir d
private lemma col_aff_aff {C : AffBase L} {x y : AffPt C.o} (hxy : x ≠ y) (r : Pts L) :
    r.val ≤ x.val.val ⊔ y.val.val ↔ cEqv C r ∈ joinLine (cEqv C x.val) (cEqv C y.val) := by
  let d := aDir hxy; let τ₁ := vEqv C x; let τ₂ := vEqv C y
  have hdiff_ne : τ₂ - τ₁ ≠ 0 := fun h0 ↦ hxy ((vEqv C).injective (sub_eq_zero.mp h0).symm)
  have hdiff_dir : VDir (τ₂ - τ₁) d := vdir_sub_iff.mpr ((pLine_iff hxy).mpr rfl)
  rw [cEqv_aff x, cEqv_aff y]
  by_cases hr : r.val ≤ C.o.valᶜ
  · let d' : DirPt C.o := ⟨r, hr⟩; change d'.val.val ≤ x.val.val ⊔ y.val.val ↔ cEqv C d'.val ∈ _
    rw [← eq_aDir_iff hxy, cEqv_dir d', mk_joinLine_iff]
    refine ⟨fun hd_eq ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
    · rw [hd_eq]; obtain ⟨β, hβ⟩ := exists_scale hdiff_ne hdiff_dir (rVec_dir d)
      refine ⟨op (-β), op β, Prod.ext ?_ (by simp)⟩
      change (-β).hom τ₁ + β.hom τ₂ = rVec d
      exact (show (-β).hom τ₁ + β.hom τ₂ = β.hom (τ₂ - τ₁) by
        change -(β.hom τ₁) + β.hom τ₂ = β.hom (τ₂ - τ₁); rw [map_sub]; abel).trans hβ
    · have hb_add : a.unop + b.unop = 0 := by
        simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul_unop, one_mul] using
          congrArg Prod.snd hab
      have h1 : b.unop.hom (τ₂ - τ₁) = rVec d' := by
        have hf := congrArg Prod.fst hab; change a.unop.hom τ₁ + b.unop.hom τ₂ = rVec d' at hf
        rw [eq_neg_of_add_eq_zero_left hb_add] at hf
        change -(b.unop.hom τ₁) + b.unop.hom τ₂ = rVec d' at hf; rw [← hf, map_sub]; abel
      exact (eq_dirOf (rVec_ne d') (rVec_dir d')).trans
        (eq_dirOf (rVec_ne d') (h1 ▸ b.unop.map_trace _ d hdiff_dir)).symm
  · let z : AffPt C.o := ⟨r, hr⟩; let τ₃ := vEqv C z
    change z.val.val ≤ x.val.val ⊔ y.val.val ↔ cEqv C z.val ∈ _; rw [sup_aDir hxy]
    change z ∈ pLine x d ↔ cEqv C z.val ∈ _; rw [← vdir_sub_iff, cEqv_aff z, mk_joinLine_iff]
    refine ⟨fun hz_dir ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
    · obtain ⟨β, hβ⟩ := exists_scale hdiff_ne hdiff_dir hz_dir
      refine ⟨op (1 - β), op β, Prod.ext ?_ (by simp [smul_eq_mul_unop])⟩
      change (1 - β).hom τ₁ + β.hom τ₂ = τ₃
      have hlin : (1 - β).hom τ₁ + β.hom τ₂ = τ₁ + β.hom (τ₂ - τ₁) := by
        change (τ₁ + -(β.hom τ₁)) + β.hom τ₂ = τ₁ + β.hom (τ₂ - τ₁); rw [map_sub]; abel
      rw [hlin, show β.hom (τ₂ - τ₁) = τ₃ - τ₁ from hβ, add_sub_cancel]
    · have hab1 : a.unop + b.unop = 1 := by
        simpa [smul_eq_mul_unop] using congrArg Prod.snd hab
      have h1 : τ₃ - τ₁ = b.unop.hom (τ₂ - τ₁) := by
        have hf := congrArg Prod.fst hab; change a.unop.hom τ₁ + b.unop.hom τ₂ = τ₃ at hf
        rw [eq_sub_of_add_eq hab1] at hf
        change τ₁ - b.unop.hom τ₁ + b.unop.hom τ₂ = τ₃ at hf; rw [← hf, map_sub]; abel
      exact h1 ▸ b.unop.map_trace _ d hdiff_dir
private lemma col_aff_dir {C : AffBase L} (x : AffPt C.o) (d : DirPt C.o) (r : Pts L) :
    r.val ≤ x.val.val ⊔ d.val.val ↔ cEqv C r ∈ joinLine (cEqv C x.val) (cEqv C d.val) := by
  let τ₁ := vEqv C x; rw [cEqv_aff x, cEqv_dir d]
  by_cases hr : r.val ≤ C.o.valᶜ
  · let d' : DirPt C.o := ⟨r, hr⟩
    have hlhs : d'.val.val ≤ x.val.val ⊔ d.val.val ↔ d' = d :=
      ⟨fun hle ↦ Subtype.ext <| AtomOrthoset.ext <| (d.val.isAtom.le_iff_eq d'.val.isAtom.1).mp
        (sup_dir_inf x d ▸ le_inf hle d'.property), fun heq ↦ heq ▸ le_sup_right⟩
    change r.val ≤ x.val.val ⊔ d.val.val ↔ _; rw [hlhs, show r = d'.val from rfl, cEqv_dir d',
      mk_joinLine_iff]
    refine ⟨fun heq ↦ ⟨0, 1, by rw [heq]; simp⟩, fun ⟨a, b, hab⟩ ↦ ?_⟩
    have ha0 : a.unop = 0 := by simpa [smul_eq_mul_unop] using congrArg Prod.snd hab
    have h1 : b.unop.hom (rVec d) = rVec d' := by
      have hf := congrArg Prod.fst hab; change a.unop.hom τ₁ + b.unop.hom (rVec d) = rVec d' at hf
      rwa [ha0, show (0 : TEnd C).hom τ₁ = 0 from rfl, zero_add] at hf
    exact (eq_dirOf (rVec_ne d') (rVec_dir d')).trans
      (eq_dirOf (rVec_ne d') (h1 ▸ b.unop.map_trace _ d (rVec_dir d))).symm
  · let z : AffPt C.o := ⟨r, hr⟩; let τ₃ := vEqv C z; change z ∈ pLine x d ↔ cEqv C z.val ∈ _
    rw [← vdir_sub_iff, cEqv_aff z, mk_joinLine_iff]; refine ⟨fun hz_dir ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
    · obtain ⟨β, hβ⟩ := exists_scale (rVec_ne d) (rVec_dir d) hz_dir
      exact ⟨1, op β, Prod.ext (by simp [hβ]) (by simp)⟩
    · have ha1 : a.unop = 1 := by simpa [smul_eq_mul_unop] using congrArg Prod.snd hab
      have h1 : τ₃ - τ₁ = b.unop.hom (rVec d) := by
        have hf := congrArg Prod.fst hab; change a.unop.hom τ₁ + b.unop.hom (rVec d) = τ₃ at hf
        rw [ha1] at hf; exact sub_eq_of_eq_add' hf.symm
      exact h1 ▸ b.unop.map_trace _ d (rVec_dir d)
private lemma col_dir_dir {C : AffBase L} {d₁ d₂ : DirPt C.o} (hd : d₁ ≠ d₂) (r : Pts L) :
    r.val ≤ d₁.val.val ⊔ d₂.val.val ↔ cEqv C r ∈ joinLine (cEqv C d₁.val) (cEqv C d₂.val) := by
  rw [cEqv_dir d₁, cEqv_dir d₂]
  by_cases hr : r.val ≤ C.o.valᶜ
  · let d₃ : DirPt C.o := ⟨r, hr⟩; change d₃.val.val ≤ d₁.val.val ⊔ d₂.val.val ↔ cEqv C d₃.val ∈ _
    rw [cEqv_dir d₃, mk_joinLine_iff]; refine ⟨fun hle ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
    · by_cases hd₃₁ : d₃ = d₁; · exact ⟨1, 0, by rw [hd₃₁]; simp⟩
      by_cases hd₃₂ : d₃ = d₂; · exact ⟨0, 1, by rw [hd₃₂]; simp⟩
      let x₁ := (rVec d₁).act (oPt C.o); have hx₁_mem : x₁ ∈ pLine (oPt C.o) d₁ := rVec_dir d₁ _
      have hd₁_sup : d₁.val.val ≤ d₃.val.val ⊔ d₂.val.val := le_sup_right.trans ((sup_atom_eq
        (ne_v hd).symm (ne_v hd₃₂).symm (sup_comm d₁.val.val d₂.val.val ▸ hle)).symm.le.trans
        (sup_comm _ _).le)
      have hcopl : x₁.val.val ≤ (oPt C.o).val.val ⊔ d₃.val.val ⊔ d₂.val.val := hx₁_mem.trans
        (sup_le (le_sup_left.trans le_sup_left) (hd₁_sup.trans (sup_le (le_sup_right.trans
        le_sup_left) le_sup_right)))
      obtain ⟨x₃, hx₃_3, hx₃_2⟩ := inter_pLine hd₃₂ hcopl
      have hx₃_ne_o : oPt C.o ≠ x₃ := fun h ↦ hd (by
        have hx₁_o : x₁ ∈ pLine (oPt C.o) d₂ := pLine_comm.mp (h ▸ hx₃_2)
        have ho_ne_x₁ : oPt C.o ≠ x₁ := fun h0 ↦ rVec_ne d₁ <| TVec.eq_of_act_eq h0.symm
        exact ((pLine_iff ho_ne_x₁).mp hx₁_mem).symm.trans ((pLine_iff ho_ne_x₁).mp hx₁_o))
      let τ₃ := vEqv C x₃ - vEqv C (oPt C.o)
      have hτ₃_ne : τ₃ ≠ 0 := fun h0 ↦ hx₃_ne_o (by
        have hact : τ₃.act (oPt C.o) = x₃ := sub_vEqv (oPt C.o) x₃; rw [h0] at hact; exact hact)
      have hrep₁_eq : rVec d₁ = vEqv C x₁ - vEqv C (oPt C.o) :=
        TVec.eq_of_act_eq (x := oPt C.o) (sub_vEqv (oPt C.o) x₁).symm
      have hdiff_d₂ : VDir (τ₃ - rVec d₁) d₂ :=
        (show τ₃ - rVec d₁ = vEqv C x₃ - vEqv C x₁ by rw [hrep₁_eq]; dsimp only [τ₃]; abel) ▸
          vdir_sub_iff.mpr hx₃_2
      obtain ⟨γ, hγ⟩ := exists_scale (rVec_ne d₂) (rVec_dir d₂) hdiff_d₂
      obtain ⟨δ, hδ⟩ := exists_scale hτ₃_ne (vdir_sub_iff.mpr hx₃_3) (rVec_dir d₃)
      refine ⟨op δ, op (γ * δ), Prod.ext ?_ (by simp)⟩
      change op δ • rVec d₁ + op (γ * δ) • rVec d₂ = rVec d₃
      rw [op_mul, mul_smul, ← smul_add, hγ, add_sub_cancel, hδ]
    · have hf : op a.unop • rVec d₁ + op b.unop • rVec d₂ = rVec d₃ := by
        simpa only [Prod.fst_add, Prod.smul_fst, op_unop] using congrArg Prod.fst hab
      exact dir_add_le_sup (a.unop.map_trace _ d₁ (rVec_dir d₁))
        (b.unop.map_trace _ d₂ (rVec_dir d₂)) (hf.symm ▸ rVec_ne d₃) (hf.symm ▸ rVec_dir d₃)
  · let z : AffPt C.o := ⟨r, hr⟩
    refine ⟨fun hle ↦ False.elim (z.property (hle.trans (sup_le d₁.property d₂.property))),
      fun hmem ↦ ?_⟩
    rw [show r = z.val from rfl, cEqv_aff z, mk_joinLine_iff] at hmem; obtain ⟨a, b, hab⟩ := hmem
    exact False.elim <| zero_ne_one (show (0 : TEnd C) = 1 by
      simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul_unop, zero_mul, add_zero] using
        congrArg Prod.snd hab)
private lemma cEqv_col {C : AffBase L} (p q r : Pts L) :
    r.val ≤ p.val ⊔ q.val ↔ cEqv C r ∈ joinLine (cEqv C p) (cEqv C q) := by
  rcases eq_or_ne p q with rfl | hpq
  · rw [sup_idem, joinLine_self]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (AtomOrthoset.ext ((p.isAtom.le_iff_eq r.isAtom.1).mp h)) ▸ Subspace.subset_span _ rfl
    · have hsp := (Subspace.mem_submodule_iff _ (cEqv C r).rep_ne_zero).mpr ((cEqv C r).mk_rep.symm
        ▸ h); rw [Subspace.submodule_span_singleton, submodule_eq (cEqv C p)] at hsp
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsp
      have heq : cEqv C r = cEqv C p := by
        rw [← (cEqv C r).mk_rep, ← (cEqv C p).mk_rep]; exact (mk_eq_mk_iff' _ _ _ _ _).mpr ⟨c, hc⟩
      exact (congrArg AtomOrthoset.val ((cEqv C).injective heq)).le
  · by_cases hp : p.val ≤ C.o.valᶜ <;> by_cases hq : q.val ≤ C.o.valᶜ
    · exact col_dir_dir (d₁ := ⟨p, hp⟩) (d₂ := ⟨q, hq⟩) (fun h ↦ hpq (congrArg Subtype.val h)) r
    · rw [sup_comm, joinLine_comm]; exact col_aff_dir ⟨q, hq⟩ ⟨p, hp⟩ r
    · exact col_aff_dir ⟨p, hp⟩ ⟨q, hq⟩ r
    · exact col_aff_aff (x := ⟨p, hp⟩) (y := ⟨q, hq⟩) (fun h ↦ hpq (congrArg Subtype.val h)) r
private lemma rk_ge_four {K H : Type u} [DivisionRing K] [AddCommGroup H] [Module K H]
    (Φ : Pts L ≃ Projectivization K H)
    (hcol : ∀ p q r : Pts L, r.val ≤ p.val ⊔ q.val ↔ Φ r ∈ joinLine (Φ p) (Φ q))
    (hht : 4 ≤ height (⊤ : L)) : 4 ≤ Module.rank K H := by
  obtain ⟨p₀, p₁, p₂, p₃, h01, h012, h0123⟩ := four_indep_atoms hht
  have hmk : ∀ q : Projectivization K H, mk K q.rep q.rep_ne_zero = q := Projectivization.mk_rep
  let f0 : Fin 0 → H := Fin.elim0; let f1 : Fin 1 → H := Fin.cons (Φ p₀).rep f0
  let f2 : Fin 2 → H := Fin.cons (Φ p₁).rep f1; let f3 : Fin 3 → H := Fin.cons (Φ p₂).rep f2
  let f4 : Fin 4 → H := Fin.cons (Φ p₃).rep f3
  have hrc : ∀ {n : ℕ} (a : H) (v : Fin n → H),
      Submodule.span K (Set.range (Fin.cons a v)) = (K ∙ a) ⊔ Submodule.span K (Set.range v) :=
    fun a v ↦ by
      have hr : Set.range (Fin.cons a v) = insert a (Set.range v) := Set.ext fun y ↦
        ⟨by rintro ⟨i, rfl⟩; refine i.cases (Or.inl ?_) (fun j ↦ Or.inr ⟨j, ?_⟩) <;> simp,
         fun h ↦ h.elim (fun hy ↦ ⟨0, hy.symm⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩⟩
      rw [hr, Submodule.span_insert]
  have hr0 : Submodule.span K (Set.range f0) = ⊥ := by
    rw [show Set.range f0 = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ i.elim0,
      Submodule.span_empty]
  have h1_not : (Φ p₁).rep ∉ Submodule.span K (Set.range f1) := fun hmem ↦ h01 <| by
    rw [hrc, hr0, sup_bot_eq] at hmem; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have heq : Φ p₁ = Φ p₀ := by
      rw [← hmk (Φ p₁), ← hmk (Φ p₀)]; exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, hc⟩
    exact (congrArg AtomOrthoset.val (Φ.injective heq)).le
  have h2_not : (Φ p₂).rep ∉ Submodule.span K (Set.range f2) := fun hmem ↦ h012 <| by
    rw [hrc, hrc, hr0, sup_bot_eq] at hmem
    obtain ⟨u₁, hu₁, u₀, hu₀, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hu₀; refine (hcol p₀ p₁ p₂).mpr ?_
    rw [← hmk (Φ p₀), ← hmk (Φ p₁), ← hmk (Φ p₂), mk_joinLine_iff]
    exact ⟨c₀, c₁, by rw [add_comm]; exact hsum⟩
  have h3_not : (Φ p₃).rep ∉ Submodule.span K (Set.range f3) := fun hmem ↦ h0123 <| by
    rw [hrc, hrc, hrc, hr0, sup_bot_eq] at hmem
    obtain ⟨c₂v₂, hc₂, rest, hrest, hsum2⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c₁v₁, hc₁, c₀v₀, hc₀, rfl⟩ := Submodule.mem_sup.mp hrest
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hc₂
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hc₁
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hc₀
    let w := c₀ • (Φ p₀).rep + c₁ • (Φ p₁).rep
    have hw_sum : w + c₂ • (Φ p₂).rep = (Φ p₃).rep := by dsimp only [w]; rw [← hsum2]; abel
    by_cases hw0 : w = 0
    · rw [hw0, zero_add] at hw_sum; have heq : Φ p₃ = Φ p₂ := by
        rw [← hmk (Φ p₃), ← hmk (Φ p₂)]; exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c₂, hw_sum⟩
      exact (congrArg AtomOrthoset.val (Φ.injective heq)).le.trans le_sup_right
    · let z := mk K w hw0; let r := Φ.symm z; have hΦr : Φ r = z := Φ.apply_symm_apply z
      have hr_01 : r.val ≤ p₀.val ⊔ p₁.val := (hcol p₀ p₁ r).mpr <| by
        rw [hΦr, ← hmk (Φ p₀), ← hmk (Φ p₁), mk_joinLine_iff]; exact ⟨c₀, c₁, rfl⟩
      have hp₃_r2 : p₃.val ≤ r.val ⊔ p₂.val := (hcol r p₂ p₃).mpr <| by
        rw [hΦr, ← hmk (Φ p₂), ← hmk (Φ p₃), mk_joinLine_iff]
        exact ⟨1, c₂, by rw [one_smul, hw_sum]⟩
      exact hp₃_r2.trans (sup_le (hr_01.trans le_sup_left) le_sup_right)
  have hli1 : LinearIndependent K f1 := linearIndependent_finCons.mpr
   ⟨linearIndependent_empty_type, fun hm ↦ (Φ p₀).rep_ne_zero ((Submodule.mem_bot K).mp (hr0 ▸ hm))⟩
  have hli4 : LinearIndependent K f4 := linearIndependent_finCons.mpr ⟨linearIndependent_finCons.mpr
    ⟨linearIndependent_finCons.mpr ⟨hli1, h1_not⟩, h2_not⟩, h3_not⟩
  simpa only [Cardinal.mk_uLift, Cardinal.mk_fin, Nat.cast_ofNat, Cardinal.lift_ofNat] using
    (hli4.comp ULift.down ULift.down_injective).cardinal_le_rank
end WithCoord
end AffineGeometry

/-- **Projective coordinatization of complete orthomodular AC lattices** (Piron 1964; Artin 1957;
Maeda & Maeda 1970, Theorem 34.2): every complete, product-irreducible, orthomodular AC lattice `L`
in universe `u` with `4 ≤ Order.height (⊤ : L)` has its atom space `Order.Orthoset.AtomOrthoset L`
line-isomorphic to `Projectivization Kᵐᵒᵖ H` for a division ring `K : Type u` and a right
`K`-vector space `H : Type u` (`Module Kᵐᵒᵖ H`) satisfying `4 ≤ Module.rank Kᵐᵒᵖ H`. -/
theorem exists_projective_coordinatization {L : Type u} [Order.CompleteOrthomodularLattice L]
    [Order.IsACLattice L] (hirr : Order.IsProductIrreducible L) (hht : 4 ≤ Order.height (⊤ : L)) :
    ∃ (K H : Type u) (_ : DivisionRing K) (_ : AddCommGroup H) (_ : Module Kᵐᵒᵖ H)
      (Φ : Order.Orthoset.AtomOrthoset L ≃ Projectivization Kᵐᵒᵖ H),
      4 ≤ Module.rank Kᵐᵒᵖ H ∧
        ∀ p q r : Order.Orthoset.AtomOrthoset L,
          r.val ≤ p.val ⊔ q.val ↔ Φ r ∈ Projectivization.joinLine (Φ p) (Φ q) := by
  obtain ⟨p₀, _, _, _, _, _, _⟩ := four_indep_atoms hht; let C : AffBase L := ⟨hirr, hht, p₀⟩; exact
    ⟨TEnd C, CSpace C, inferInstance, inferInstance, inferInstance, cEqv C, rk_ge_four (cEqv C)
    cEqv_col hht, cEqv_col⟩
end PaperLib.OrthomodularSpace
