module

public import PaperLib.Order.Lattice.CanonicalExtension.Defs

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Canonical Extensions: Closed/Open Elements, Density, Compactness, and Closure Laws

This module develops closed elements (`Order.CanonicalExtension.IsClosed`), open elements
(`Order.CanonicalExtension.IsOpen`), join-density of closed elements (`eq_sSup_isClosed`),
meet-density of open elements (`eq_sInf_isOpen`), directed compactness
(`iInf_le_iSup_of_directed`, `IsClosed.le_isOpen_iff_exists`), interior/closure operators
(`interior`, `closure`), binary and arbitrary meet/join closure laws (`IsClosed.sup`,
`IsOpen.inf`, `isClosed_sInf`, `isOpen_sSup`), and binary Ackermann compactness
(`inf_isClosed_le_isOpen_iff`, `isClosed_le_sup_isOpen_iff`).

## Main declarations

- `Order.CanonicalExtension.IsDownDirected`, `Order.CanonicalExtension.IsUpDirected`,
  `Order.CanonicalExtension.IsClosed`, `Order.CanonicalExtension.IsOpen`: directedness and closed
  and open elements in `Order.CanonicalExtension A`.
- `Order.CanonicalExtension.eq_sSup_isClosed`, `Order.CanonicalExtension.eq_sInf_isOpen`,
  `Order.CanonicalExtension.iInf_le_iSup_of_directed`,
  `Order.CanonicalExtension.IsClosed.le_isOpen_iff_exists`: density and compactness.
- `Order.CanonicalExtension.interior`, `Order.CanonicalExtension.closure`,
  `Order.CanonicalExtension.isOpen_interior`, `Order.CanonicalExtension.isClosed_closure`:
  interior and closure operators on `Order.CanonicalExtension A`.
- `Order.CanonicalExtension.IsClosed.sup`, `Order.CanonicalExtension.IsOpen.inf`,
  `Order.CanonicalExtension.isClosed_sInf`, `Order.CanonicalExtension.isOpen_sSup`,
  `Order.CanonicalExtension.inf_isClosed_le_isOpen_iff`,
  `Order.CanonicalExtension.isClosed_le_sup_isOpen_iff`: closure laws and binary compactness.

## References

* Andrea De Domenico, Ali Farjami, Krishna Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
  et al., *Obligations and permissions, algebraically*, arXiv:2403.03148 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open Set

namespace Order.CanonicalExtension

/-! ### Closed and open elements, density, and compactness -/

section BasicClosedOpen

variable {A : Type u} [Preorder A]

/-- A subset `D : Set A` is nonempty and downward-directed. -/
def IsDownDirected (D : Set A) : Prop := D.Nonempty ∧ DirectedOn (· ≥ ·) D

/-- A subset `U : Set A` is nonempty and upward-directed. -/
def IsUpDirected (U : Set A) : Prop := U.Nonempty ∧ DirectedOn (· ≤ ·) U

/-- Definitional unfolding of `Order.CanonicalExtension.IsDownDirected`. -/
theorem isDownDirected_def (D : Set A) :
    IsDownDirected D = (D.Nonempty ∧ DirectedOn (· ≥ ·) D) := rfl

/-- Definitional unfolding of `Order.CanonicalExtension.IsUpDirected`. -/
theorem isUpDirected_def (U : Set A) :
    IsUpDirected U = (U.Nonempty ∧ DirectedOn (· ≤ ·) U) := rfl

/-- An element `k : Order.CanonicalExtension A` is **closed** if `k = closedOfFilter F` for some
filter `F` (equivalently, `k` is the meet of a nonempty down-directed subset of `A`). -/
def IsClosed (k : CanonicalExtension A) : Prop :=
  ∃ F : Order.PFilter A, k = closedOfFilter F

/-- An element `o : Order.CanonicalExtension A` is **open** if `o = openOfIdeal I` for some
ideal `I` (equivalently, `o` is the join of a nonempty up-directed subset of `A`). -/
def IsOpen (o : CanonicalExtension A) : Prop :=
  ∃ I : Order.Ideal A, o = openOfIdeal I

/-- Definitional unfolding of `Order.CanonicalExtension.IsClosed`. -/
theorem isClosed_def (k : CanonicalExtension A) :
    IsClosed k = ∃ F : Order.PFilter A, k = closedOfFilter F := rfl

/-- Definitional unfolding of `Order.CanonicalExtension.IsOpen`. -/
theorem isOpen_def (o : CanonicalExtension A) :
    IsOpen o = ∃ I : Order.Ideal A, o = openOfIdeal I := rfl

@[simp]
theorem isClosed_closedOfFilter (F : Order.PFilter A) : IsClosed (closedOfFilter F) := ⟨F, rfl⟩

@[simp]
theorem isOpen_openOfIdeal (I : Order.Ideal A) : IsOpen (openOfIdeal I) := ⟨I, rfl⟩

@[simp]
theorem isClosed_toCE (a : A) : IsClosed (toCE a) := ⟨Order.PFilter.principal a, rfl⟩

@[simp]
theorem isOpen_toCE (a : A) : IsOpen (toCE a) :=
  ⟨Order.Ideal.principal a, toCE_eq_openOfIdeal a⟩

/-- Helper turning a nonempty down-directed subset `D` into its upward-closed filter. -/
private def pfilterOfDirected {D : Set A} (hne : D.Nonempty) (hdir : DirectedOn (· ≥ ·) D) :
    Order.PFilter A :=
  let F : Set A := {x | ∃ d ∈ D, d ≤ x}
  have hF : Order.IsPFilter F := Order.IsPFilter.of_def (P := A) (F := F)
    (hne.mono fun _ hd ↦ ⟨_, hd, le_rfl⟩)
    (fun _ ⟨a, ha, hax⟩ _ ⟨b, hb, hby⟩ ↦
      let ⟨c, hc, hca, hcb⟩ := hdir a ha b hb
      ⟨c, ⟨c, hc, le_rfl⟩, hca.trans hax, hcb.trans hby⟩)
    (fun hxy ⟨a, ha, hax⟩ ↦ ⟨a, ha, hax.trans hxy⟩)
  hF.toPFilter

private lemma mem_pfilterOfDirected_iff {D : Set A} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≥ ·) D) {x : A} :
    x ∈ pfilterOfDirected hne hdir ↔ ∃ d ∈ D, d ≤ x := Iff.rfl

private lemma closedOfFilter_pfilterOfDirected {D : Set A} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≥ ·) D) :
    closedOfFilter (pfilterOfDirected hne hdir) = ⨅ a ∈ D, toCE a := by
  refine le_antisymm
    (le_iInf₂ fun d hd ↦ closedOfFilter_le_toCE_iff.mpr
      ((mem_pfilterOfDirected_iff hne hdir).mpr ⟨d, hd, le_rfl⟩)) ?_
  rw [closedOfFilter_eq_iInf]
  refine le_iInf₂ fun _ hx ↦ ?_
  obtain ⟨d, hd, hdx⟩ := (mem_pfilterOfDirected_iff hne hdir).mp hx
  exact (iInf₂_le d hd).trans (toCE_mono hdx)

/-- Helper turning a nonempty up-directed subset `U` into its downward-closed ideal. -/
private def idealOfDirected {U : Set A} (hne : U.Nonempty) (hdir : DirectedOn (· ≤ ·) U) :
    Order.Ideal A :=
  let I : Set A := {x | ∃ u ∈ U, x ≤ u}
  have hI : Order.IsIdeal I :=
    { IsLowerSet := fun _ _ hxy ⟨a, ha, hya⟩ ↦ ⟨a, ha, hxy.trans hya⟩
      Nonempty := hne.mono fun _ hu ↦ ⟨_, hu, le_rfl⟩
      Directed := fun _ ⟨a, ha, hxa⟩ _ ⟨b, hb, hyb⟩ ↦
        let ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
        ⟨c, ⟨c, hc, le_rfl⟩, hxa.trans hac, hyb.trans hbc⟩ }
  hI.toIdeal

private lemma mem_idealOfDirected_iff {U : Set A} (hne : U.Nonempty)
    (hdir : DirectedOn (· ≤ ·) U) {x : A} :
    x ∈ idealOfDirected hne hdir ↔ ∃ u ∈ U, x ≤ u := Iff.rfl

private lemma openOfIdeal_idealOfDirected {U : Set A} (hne : U.Nonempty)
    (hdir : DirectedOn (· ≤ ·) U) :
    openOfIdeal (idealOfDirected hne hdir) = ⨆ a ∈ U, toCE a := by
  refine le_antisymm ?_
    (iSup₂_le fun u hu ↦ toCE_le_openOfIdeal_iff.mpr
      ((mem_idealOfDirected_iff hne hdir).mpr ⟨u, hu, le_rfl⟩))
  rw [openOfIdeal_eq_iSup]
  refine iSup₂_le fun _ hx ↦ ?_
  obtain ⟨u, hu, hxu⟩ := (mem_idealOfDirected_iff hne hdir).mp hx
  exact le_trans (toCE_mono hxu) (le_iSup_of_le u (le_iSup_of_le hu le_rfl))

/-- Characterization of closed elements as meets of nonempty down-directed subsets of `A`. -/
theorem isClosed_iff_exists_directed {k : CanonicalExtension A} :
    IsClosed k ↔ ∃ D : Set A, D.Nonempty ∧ DirectedOn (· ≥ ·) D ∧ k = ⨅ a ∈ D, toCE a := by
  refine ⟨fun ⟨F, hk⟩ ↦ ⟨F, F.nonempty, F.directed, hk.trans (closedOfFilter_eq_iInf F)⟩,
    fun ⟨D, hne, hdir, hk⟩ ↦ ⟨pfilterOfDirected hne hdir,
      hk.trans (closedOfFilter_pfilterOfDirected hne hdir).symm⟩⟩

/-- Characterization of open elements as joins of nonempty up-directed subsets of `A`. -/
theorem isOpen_iff_exists_directed {o : CanonicalExtension A} :
    IsOpen o ↔ ∃ U : Set A, U.Nonempty ∧ DirectedOn (· ≤ ·) U ∧ o = ⨆ a ∈ U, toCE a := by
  refine ⟨fun ⟨I, ho⟩ ↦ ⟨I, I.nonempty, I.directed, ho.trans (openOfIdeal_eq_iSup I)⟩,
    fun ⟨U, hne, hdir, ho⟩ ↦ ⟨idealOfDirected hne hdir,
      ho.trans (openOfIdeal_idealOfDirected hne hdir).symm⟩⟩

/-- A meet of a nonempty down-directed subset of `A` in `Order.CanonicalExtension A` is closed. -/
theorem isClosed_iInf_of_directed {D : Set A} (hne : D.Nonempty) (hdir : DirectedOn (· ≥ ·) D) :
    IsClosed (⨅ a ∈ D, toCE a) :=
  isClosed_iff_exists_directed.mpr ⟨D, hne, hdir, rfl⟩

/-- A join of a nonempty up-directed subset of `A` in `Order.CanonicalExtension A` is open. -/
theorem isOpen_iSup_of_directed {U : Set A} (hne : U.Nonempty) (hdir : DirectedOn (· ≤ ·) U) :
    IsOpen (⨆ a ∈ U, toCE a) :=
  isOpen_iff_exists_directed.mpr ⟨U, hne, hdir, rfl⟩

/-- Density (join of closed elements): every element of `Order.CanonicalExtension A` is the
supremum of the closed elements below it. -/
theorem eq_sSup_isClosed (x : CanonicalExtension A) :
    x = sSup {k : CanonicalExtension A | IsClosed k ∧ k ≤ x} := by
  refine le_antisymm ?_ (sSup_le fun _ hk ↦ hk.2)
  conv_lhs => rw [eq_sSup_closedOfFilter x]
  refine sSup_le ?_
  rintro _ ⟨F, hF, rfl⟩
  exact le_sSup ⟨isClosed_closedOfFilter F, closedOfFilter_le_iff.mpr hF⟩

/-- Density (meet of open elements): every element of `Order.CanonicalExtension A` is the
infimum of the open elements above it. -/
theorem eq_sInf_isOpen (x : CanonicalExtension A) :
    x = sInf {o : CanonicalExtension A | IsOpen o ∧ x ≤ o} := by
  refine le_antisymm (le_sInf fun _ ho ↦ ho.2) ?_
  conv_rhs => rw [eq_sInf_openOfIdeal x]
  refine le_sInf ?_
  rintro _ ⟨I, hI, rfl⟩
  exact sInf_le ⟨isOpen_openOfIdeal I, le_openOfIdeal_iff.mpr hI⟩

/-- Closed-density order characterization: `u ≤ v` iff every closed `k ≤ u` satisfies `k ≤ v`. -/
theorem le_iff_forall_isClosed_le {u v : CanonicalExtension A} :
    u ≤ v ↔ ∀ k : CanonicalExtension A, IsClosed k → k ≤ u → k ≤ v :=
  ⟨fun huv _ _ hku ↦ hku.trans huv, fun h ↦ by
    rw [eq_sSup_isClosed u]
    exact sSup_le fun k hk ↦ h k hk.1 hk.2⟩

/-- Open-density order characterization: `u ≤ v` iff every open `o ≥ v` satisfies `u ≤ o`. -/
theorem le_iff_forall_le_isOpen {u v : CanonicalExtension A} :
    u ≤ v ↔ ∀ o : CanonicalExtension A, IsOpen o → v ≤ o → u ≤ o :=
  ⟨fun huv _ _ hvo ↦ huv.trans hvo, fun h ↦ by
    rw [eq_sInf_isOpen v]
    exact le_sInf fun o ho ↦ h o ho.1 ho.2⟩

/-- Order between closed elements reduces to upper bounds in `A`. -/
theorem IsClosed.le_isClosed_iff {k₁ k₂ : CanonicalExtension A} (hk₂ : IsClosed k₂) :
    k₁ ≤ k₂ ↔ ∀ b : A, k₂ ≤ toCE b → k₁ ≤ toCE b := by
  refine ⟨fun h b hb ↦ h.trans hb, fun h ↦ ?_⟩
  rcases hk₂ with ⟨F, rfl⟩
  rw [closedOfFilter_eq_iInf]
  exact le_iInf₂ fun b hb ↦ h b (closedOfFilter_le_toCE_iff.mpr hb)

/-- Order between open elements reduces to lower bounds in `A`. -/
theorem IsOpen.le_isOpen_iff {o₁ o₂ : CanonicalExtension A} (ho₁ : IsOpen o₁) :
    o₁ ≤ o₂ ↔ ∀ b : A, toCE b ≤ o₁ → toCE b ≤ o₂ := by
  refine ⟨fun h b hb ↦ hb.trans h, fun h ↦ ?_⟩
  rcases ho₁ with ⟨I, rfl⟩
  rw [openOfIdeal_eq_iSup]
  exact iSup₂_le fun b hb ↦ h b (toCE_le_openOfIdeal_iff.mpr hb)

/-- Compactness for closed `≤` open: if `k` is closed and `o` is open with `k ≤ o`, then
`k ≤ toCE a ≤ o` for some `a : A`. -/
theorem IsClosed.le_isOpen_iff_exists {k o : CanonicalExtension A}
    (hk : IsClosed k) (ho : IsOpen o) :
    k ≤ o ↔ ∃ a : A, k ≤ toCE a ∧ toCE a ≤ o := by
  refine ⟨fun hko ↦ ?_, fun ⟨a, hka, hao⟩ ↦ hka.trans hao⟩
  rcases hk with ⟨F, rfl⟩
  rcases ho with ⟨I, rfl⟩
  obtain ⟨c, hcF, hcI⟩ := closedOfFilter_le_openOfIdeal_iff.mp hko
  exact ⟨c, closedOfFilter_le_toCE_iff.mpr hcF, toCE_le_openOfIdeal_iff.mpr hcI⟩

/-- Directed compactness: if `D` is nonempty down-directed and `U` is nonempty up-directed, then
`⨅ a ∈ D, toCE a ≤ ⨆ b ∈ U, toCE b` iff `∃ a ∈ D, ∃ b ∈ U, a ≤ b`. -/
theorem iInf_le_iSup_of_directed {D U : Set A}
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≥ ·) D)
    (hUne : U.Nonempty) (hUdir : DirectedOn (· ≤ ·) U) :
    (⨅ a ∈ D, toCE a) ≤ (⨆ b ∈ U, toCE b) ↔ ∃ a ∈ D, ∃ b ∈ U, a ≤ b := by
  rw [← closedOfFilter_pfilterOfDirected hDne hDdir, ← openOfIdeal_idealOfDirected hUne hUdir,
    closedOfFilter_le_openOfIdeal_iff_exists]
  refine ⟨fun ⟨_, hxF, _, hyI, hxy⟩ ↦ ?_, fun ⟨a, haD, b, hbU, hab⟩ ↦ ?_⟩
  · obtain ⟨a, haD, hax⟩ := (mem_pfilterOfDirected_iff hDne hDdir).mp hxF
    obtain ⟨b, hbU, hyb⟩ := (mem_idealOfDirected_iff hUne hUdir).mp hyI
    exact ⟨a, haD, b, hbU, hax.trans (hxy.trans hyb)⟩
  · exact ⟨a, (mem_pfilterOfDirected_iff hDne hDdir).mpr ⟨a, haD, le_rfl⟩,
      b, (mem_idealOfDirected_iff hUne hUdir).mpr ⟨b, hbU, le_rfl⟩, hab⟩

/-- Compactness for `k ≤ ⨆ b ∈ U, toCE b` when `k` is closed and `U` is nonempty up-directed. -/
theorem IsClosed.le_iSup_of_directed {k : CanonicalExtension A} (hk : IsClosed k)
    {U : Set A} (hUne : U.Nonempty) (hUdir : DirectedOn (· ≤ ·) U) :
    k ≤ (⨆ b ∈ U, toCE b) ↔ ∃ b ∈ U, k ≤ toCE b := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hbU, hkb⟩ ↦ le_trans hkb (le_iSup_of_le b (le_iSup_of_le hbU le_rfl))⟩
  rcases hk with ⟨F, rfl⟩
  rw [closedOfFilter_eq_iInf] at h
  obtain ⟨a, haF, b, hbU, hab⟩ := (iInf_le_iSup_of_directed F.nonempty F.directed hUne hUdir).mp h
  exact ⟨b, hbU, (closedOfFilter_le_toCE_iff.mpr haF).trans (toCE_mono hab)⟩

/-- Compactness for `⨅ a ∈ D, toCE a ≤ o` when `o` is open and `D` is nonempty down-directed. -/
theorem IsOpen.iInf_le_of_directed {o : CanonicalExtension A} (ho : IsOpen o)
    {D : Set A} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≥ ·) D) :
    (⨅ a ∈ D, toCE a) ≤ o ↔ ∃ a ∈ D, toCE a ≤ o := by
  refine ⟨fun h ↦ ?_, fun ⟨a, haD, hao⟩ ↦ (iInf₂_le a haD).trans hao⟩
  rcases ho with ⟨I, rfl⟩
  rw [openOfIdeal_eq_iSup] at h
  obtain ⟨a, haD, b, hbI, hab⟩ := (iInf_le_iSup_of_directed hDne hDdir I.nonempty I.directed).mp h
  exact ⟨a, haD, (toCE_mono hab).trans (toCE_le_openOfIdeal_iff.mpr hbI)⟩

/-- Compactness for `k ≤ toCE b` when `k = ⨅ a ∈ D, toCE a` with `D` nonempty down-directed. -/
theorem iInf_le_toCE_of_directed {D : Set A} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≥ ·) D)
    {b : A} :
    (⨅ a ∈ D, toCE a) ≤ toCE b ↔ ∃ a ∈ D, a ≤ b := by
  rw [← closedOfFilter_pfilterOfDirected hDne hDdir, closedOfFilter_le_toCE_iff,
    mem_pfilterOfDirected_iff]

/-- Compactness for `toCE a ≤ o` when `o = ⨆ b ∈ U, toCE b` with `U` nonempty up-directed. -/
theorem toCE_le_iSup_of_directed {U : Set A} (hUne : U.Nonempty) (hUdir : DirectedOn (· ≤ ·) U)
    {a : A} :
    toCE a ≤ (⨆ b ∈ U, toCE b) ↔ ∃ b ∈ U, a ≤ b := by
  rw [← openOfIdeal_idealOfDirected hUne hUdir, toCE_le_openOfIdeal_iff,
    mem_idealOfDirected_iff]

/-- The interior operator `int(u) := ⋁ {o ∈ O(A^δ) | o ≤ u}` on `Order.CanonicalExtension A`. -/
def interior (u : CanonicalExtension A) : CanonicalExtension A :=
  sSup {o : CanonicalExtension A | IsOpen o ∧ o ≤ u}

/-- Definitional unfolding of `Order.CanonicalExtension.interior`. -/
theorem interior_def (u : CanonicalExtension A) :
    interior u = sSup {o : CanonicalExtension A | IsOpen o ∧ o ≤ u} := rfl

/-- The closure operator `cl(u) := ⋀ {k ∈ K(A^δ) | u ≤ k}` on `Order.CanonicalExtension A`. -/
def closure (u : CanonicalExtension A) : CanonicalExtension A :=
  sInf {k : CanonicalExtension A | IsClosed k ∧ u ≤ k}

/-- Definitional unfolding of `Order.CanonicalExtension.closure`. -/
theorem closure_def (u : CanonicalExtension A) :
    closure u = sInf {k : CanonicalExtension A | IsClosed k ∧ u ≤ k} := rfl

/-- `interior u ≤ u` for all `u : Order.CanonicalExtension A`. -/
theorem interior_le (u : CanonicalExtension A) : interior u ≤ u :=
  sSup_le fun _ ho ↦ ho.2

/-- `u ≤ closure u` for all `u : Order.CanonicalExtension A`. -/
theorem le_closure (u : CanonicalExtension A) : u ≤ closure u :=
  le_sInf fun _ hk ↦ hk.2

/-- For open `o`, `o ≤ interior u ↔ o ≤ u`. -/
theorem IsOpen.le_interior_iff {o u : CanonicalExtension A} (ho : IsOpen o) :
    o ≤ interior u ↔ o ≤ u :=
  ⟨fun h ↦ h.trans (interior_le u), fun h ↦ le_sSup ⟨ho, h⟩⟩

/-- For closed `k`, `closure u ≤ k ↔ u ≤ k`. -/
theorem IsClosed.closure_le_iff {u k : CanonicalExtension A} (hk : IsClosed k) :
    closure u ≤ k ↔ u ≤ k :=
  ⟨fun h ↦ (le_closure u).trans h, fun h ↦ sInf_le ⟨hk, h⟩⟩

/-- `Order.CanonicalExtension.interior` is monotone. -/
theorem interior_mono : Monotone (interior : CanonicalExtension A → CanonicalExtension A) :=
  fun _ _ huv ↦ sSup_le_sSup fun _ ⟨ho, hle⟩ ↦ ⟨ho, hle.trans huv⟩

/-- `Order.CanonicalExtension.closure` is monotone. -/
theorem closure_mono : Monotone (closure : CanonicalExtension A → CanonicalExtension A) :=
  fun _ _ huv ↦ sInf_le_sInf fun _ ⟨hk, hle⟩ ↦ ⟨hk, huv.trans hle⟩

/-- `interior u` coincides with `⨆ (a : A) (_ : toCE a ≤ u), toCE a`. -/
theorem interior_eq_iSup_toCE (u : CanonicalExtension A) :
    interior u = ⨆ (a : A) (_ : toCE a ≤ u), toCE a := by
  refine le_antisymm (sSup_le ?_) (iSup₂_le fun a ha ↦ le_sSup ⟨isOpen_toCE a, ha⟩)
  rintro o ⟨⟨I, rfl⟩, ho⟩
  rw [openOfIdeal_eq_iSup] at ho ⊢
  refine iSup₂_le fun a haI ↦ ?_
  have haI_le : toCE a ≤ ⨆ x ∈ (I : Set A), toCE x := le_iSup_of_le a (le_iSup_of_le haI le_rfl)
  have ha_le : toCE a ≤ u := le_trans haI_le ho
  exact le_iSup_of_le a (le_iSup_of_le ha_le le_rfl)

/-- `closure u` coincides with `⨅ (a : A) (_ : u ≤ toCE a), toCE a`. -/
theorem closure_eq_iInf_toCE (u : CanonicalExtension A) :
    closure u = ⨅ (a : A) (_ : u ≤ toCE a), toCE a := by
  refine le_antisymm (le_iInf₂ fun a ha ↦ sInf_le ⟨isClosed_toCE a, ha⟩) (le_sInf ?_)
  rintro k ⟨⟨F, rfl⟩, hk⟩
  rw [closedOfFilter_eq_iInf] at hk ⊢
  refine le_iInf₂ fun a haF ↦ ?_
  have hle_a : u ≤ toCE a := le_trans hk (iInf_le_of_le a (iInf_le_of_le haF le_rfl))
  exact iInf_le_of_le a (iInf_le_of_le hle_a le_rfl)

end BasicClosedOpen

/-! ### Closure of closed and open elements under meets and joins -/

section ClosureSup

variable {A : Type u} [SemilatticeSup A]

/-- In a join-semilattice `A`, the binary join of two closed elements is closed. -/
theorem IsClosed.sup {k₁ k₂ : CanonicalExtension A}
    (hk₁ : IsClosed k₁) (hk₂ : IsClosed k₂) : IsClosed (k₁ ⊔ k₂) := by
  rcases isClosed_iff_exists_directed.mp hk₁ with ⟨D₁, h1ne, h1dir, rfl⟩
  rcases isClosed_iff_exists_directed.mp hk₂ with ⟨D₂, h2ne, h2dir, rfl⟩
  let D : Set A := {x | ∃ c₁ ∈ D₁, ∃ c₂ ∈ D₂, x = c₁ ⊔ c₂}
  have hDne : D.Nonempty :=
    let ⟨c₁, h₁⟩ := h1ne; let ⟨c₂, h₂⟩ := h2ne
    ⟨c₁ ⊔ c₂, c₁, h₁, c₂, h₂, rfl⟩
  have hDdir : DirectedOn (· ≥ ·) D := by
    rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩ _ ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    obtain ⟨e₁, he₁, hec₁, hed₁⟩ := h1dir c₁ hc₁ d₁ hd₁
    obtain ⟨e₂, he₂, hec₂, hed₂⟩ := h2dir c₂ hc₂ d₂ hd₂
    exact ⟨e₁ ⊔ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, sup_le_sup hec₁ hec₂, sup_le_sup hed₁ hed₂⟩
  have heq : (⨅ a ∈ D₁, toCE a) ⊔ (⨅ b ∈ D₂, toCE b) = ⨅ x ∈ D, toCE x := by
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ ?_
      rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      rw [toCE_sup]
      exact sup_le_sup (iInf₂_le c₁ hc₁) (iInf₂_le c₂ hc₂)
    · rw [le_iff_forall_le_isOpen]
      intro o ho hsup
      rw [sup_le_iff] at hsup
      obtain ⟨c₁, hc₁, hc₁o⟩ := (ho.iInf_le_of_directed h1ne h1dir).mp hsup.1
      obtain ⟨c₂, hc₂, hc₂o⟩ := (ho.iInf_le_of_directed h2ne h2dir).mp hsup.2
      refine (iInf₂_le (c₁ ⊔ c₂) ⟨c₁, hc₁, c₂, hc₂, rfl⟩).trans ?_
      rw [toCE_sup]
      exact sup_le hc₁o hc₂o
  rw [heq]
  exact isClosed_iInf_of_directed hDne hDdir

/-- In a join-semilattice `A`, the binary join of two open elements is open. -/
theorem IsOpen.sup {o₁ o₂ : CanonicalExtension A}
    (ho₁ : IsOpen o₁) (ho₂ : IsOpen o₂) : IsOpen (o₁ ⊔ o₂) := by
  rcases isOpen_iff_exists_directed.mp ho₁ with ⟨U₁, h1ne, h1dir, rfl⟩
  rcases isOpen_iff_exists_directed.mp ho₂ with ⟨U₂, h2ne, h2dir, rfl⟩
  let U : Set A := {x | ∃ c₁ ∈ U₁, ∃ c₂ ∈ U₂, x = c₁ ⊔ c₂}
  have hUne : U.Nonempty :=
    let ⟨c₁, h₁⟩ := h1ne; let ⟨c₂, h₂⟩ := h2ne
    ⟨c₁ ⊔ c₂, c₁, h₁, c₂, h₂, rfl⟩
  have hUdir : DirectedOn (· ≤ ·) U := by
    rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩ _ ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    obtain ⟨e₁, he₁, hce₁, hde₁⟩ := h1dir c₁ hc₁ d₁ hd₁
    obtain ⟨e₂, he₂, hce₂, hde₂⟩ := h2dir c₂ hc₂ d₂ hd₂
    exact ⟨e₁ ⊔ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, sup_le_sup hce₁ hce₂, sup_le_sup hde₁ hde₂⟩
  have heq : (⨆ a ∈ U₁, toCE a) ⊔ (⨆ b ∈ U₂, toCE b) = ⨆ x ∈ U, toCE x := by
    refine le_antisymm ?_ ?_
    · refine sup_le (iSup₂_le fun c₁ hc₁ ↦ ?_) (iSup₂_le fun c₂ hc₂ ↦ ?_)
      · obtain ⟨d₂, hd₂⟩ := h2ne
        have hmem : c₁ ⊔ d₂ ∈ U := ⟨c₁, hc₁, d₂, hd₂, rfl⟩
        exact le_trans (toCE_mono le_sup_left)
          (le_iSup_of_le (c₁ ⊔ d₂) (le_iSup_of_le hmem le_rfl))
      · obtain ⟨d₁, hd₁⟩ := h1ne
        have hmem : d₁ ⊔ c₂ ∈ U := ⟨d₁, hd₁, c₂, hc₂, rfl⟩
        exact le_trans (toCE_mono le_sup_right)
          (le_iSup_of_le (d₁ ⊔ c₂) (le_iSup_of_le hmem le_rfl))
    · refine iSup₂_le ?_
      rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      rw [toCE_sup]
      have h₁ : toCE c₁ ≤ ⨆ a ∈ U₁, toCE a := le_iSup_of_le c₁ (le_iSup_of_le hc₁ le_rfl)
      have h₂ : toCE c₂ ≤ ⨆ b ∈ U₂, toCE b := le_iSup_of_le c₂ (le_iSup_of_le hc₂ le_rfl)
      exact sup_le_sup h₁ h₂
  rw [heq]
  exact isOpen_iSup_of_directed hUne hUdir

/-- Binary compactness on joins of open elements: in a join-semilattice, if `k` is closed and
`o₁, o₂` are open, then `k ≤ o₁ ⊔ o₂` iff
`∃ b₁ b₂, toCE b₁ ≤ o₁ ∧ toCE b₂ ≤ o₂ ∧ k ≤ toCE (b₁ ⊔ b₂)`. -/
theorem isClosed_le_sup_isOpen_iff {k o₁ o₂ : CanonicalExtension A}
    (hk : IsClosed k) (ho₁ : IsOpen o₁) (ho₂ : IsOpen o₂) :
    k ≤ o₁ ⊔ o₂ ↔ ∃ b₁ b₂ : A, toCE b₁ ≤ o₁ ∧ toCE b₂ ≤ o₂ ∧ k ≤ toCE (b₁ ⊔ b₂) := by
  refine ⟨fun h ↦ ?_, fun ⟨b₁, b₂, hb₁, hb₂, hb⟩ ↦ ?_⟩
  · rcases ho₁ with ⟨I₁, rfl⟩
    rcases ho₂ with ⟨I₂, rfl⟩
    let U : Set A := {x : A | ∃ c₁ ∈ I₁, ∃ c₂ ∈ I₂, x = c₁ ⊔ c₂}
    have hUne : U.Nonempty :=
      let ⟨c₁, hc₁⟩ := I₁.nonempty; let ⟨c₂, hc₂⟩ := I₂.nonempty
      ⟨c₁ ⊔ c₂, c₁, hc₁, c₂, hc₂, rfl⟩
    have hUdir : DirectedOn (· ≤ ·) U := by
      rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩ _ ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      obtain ⟨e₁, he₁, hce₁, hde₁⟩ := I₁.directed c₁ hc₁ d₁ hd₁
      obtain ⟨e₂, he₂, hce₂, hde₂⟩ := I₂.directed c₂ hc₂ d₂ hd₂
      exact ⟨e₁ ⊔ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, sup_le_sup hce₁ hce₂, sup_le_sup hde₁ hde₂⟩
    have hsup_eq : openOfIdeal I₁ ⊔ openOfIdeal I₂ = ⨆ x ∈ U, toCE x := by
      rw [openOfIdeal_eq_iSup I₁, openOfIdeal_eq_iSup I₂]
      refine le_antisymm (sup_le (iSup₂_le fun c₁ hc₁ ↦ ?_) (iSup₂_le fun c₂ hc₂ ↦ ?_))
        (iSup₂_le ?_)
      · obtain ⟨d₂, hd₂⟩ := I₂.nonempty
        have hmem : c₁ ⊔ d₂ ∈ U := ⟨c₁, hc₁, d₂, hd₂, rfl⟩
        exact le_trans (toCE_mono le_sup_left)
          (le_iSup_of_le (c₁ ⊔ d₂) (le_iSup_of_le hmem le_rfl))
      · obtain ⟨d₁, hd₁⟩ := I₁.nonempty
        have hmem : d₁ ⊔ c₂ ∈ U := ⟨d₁, hd₁, c₂, hc₂, rfl⟩
        exact le_trans (toCE_mono le_sup_right)
          (le_iSup_of_le (d₁ ⊔ c₂) (le_iSup_of_le hmem le_rfl))
      · rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
        rw [toCE_sup]
        have h₁ : toCE c₁ ≤ ⨆ a ∈ (I₁ : Set A), toCE a :=
          le_iSup_of_le c₁ (le_iSup_of_le hc₁ le_rfl)
        have h₂ : toCE c₂ ≤ ⨆ b ∈ (I₂ : Set A), toCE b :=
          le_iSup_of_le c₂ (le_iSup_of_le hc₂ le_rfl)
        exact sup_le_sup h₁ h₂
    rw [hsup_eq] at h
    obtain ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, hkx⟩ := (hk.le_iSup_of_directed hUne hUdir).mp h
    exact ⟨b₁, b₂, toCE_le_openOfIdeal_iff.mpr hb₁, toCE_le_openOfIdeal_iff.mpr hb₂, hkx⟩
  · exact hb.trans (by rw [toCE_sup]; exact sup_le_sup hb₁ hb₂)

end ClosureSup

section ClosureInf

variable {A : Type u} [SemilatticeInf A]

/-- In a meet-semilattice `A`, the binary meet of two open elements is open. -/
theorem IsOpen.inf {o₁ o₂ : CanonicalExtension A}
    (ho₁ : IsOpen o₁) (ho₂ : IsOpen o₂) : IsOpen (o₁ ⊓ o₂) := by
  rcases isOpen_iff_exists_directed.mp ho₁ with ⟨U₁, h1ne, h1dir, rfl⟩
  rcases isOpen_iff_exists_directed.mp ho₂ with ⟨U₂, h2ne, h2dir, rfl⟩
  let U : Set A := {x | ∃ c₁ ∈ U₁, ∃ c₂ ∈ U₂, x = c₁ ⊓ c₂}
  have hUne : U.Nonempty :=
    let ⟨c₁, h₁⟩ := h1ne; let ⟨c₂, h₂⟩ := h2ne
    ⟨c₁ ⊓ c₂, c₁, h₁, c₂, h₂, rfl⟩
  have hUdir : DirectedOn (· ≤ ·) U := by
    rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩ _ ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    obtain ⟨e₁, he₁, hce₁, hde₁⟩ := h1dir c₁ hc₁ d₁ hd₁
    obtain ⟨e₂, he₂, hce₂, hde₂⟩ := h2dir c₂ hc₂ d₂ hd₂
    exact ⟨e₁ ⊓ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, inf_le_inf hce₁ hce₂, inf_le_inf hde₁ hde₂⟩
  have heq : (⨆ a ∈ U₁, toCE a) ⊓ (⨆ b ∈ U₂, toCE b) = ⨆ x ∈ U, toCE x := by
    refine le_antisymm ?_ ?_
    · rw [le_iff_forall_isClosed_le]
      intro k hk hinf
      rw [le_inf_iff] at hinf
      obtain ⟨c₁, hc₁, hkc₁⟩ := (hk.le_iSup_of_directed h1ne h1dir).mp hinf.1
      obtain ⟨c₂, hc₂, hkc₂⟩ := (hk.le_iSup_of_directed h2ne h2dir).mp hinf.2
      refine le_trans ?_ (le_iSup_of_le (c₁ ⊓ c₂) (le_iSup_of_le ⟨c₁, hc₁, c₂, hc₂, rfl⟩ le_rfl))
      rw [toCE_inf]
      exact le_inf hkc₁ hkc₂
    · refine iSup₂_le ?_
      rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      rw [toCE_inf]
      have h₁ : toCE c₁ ≤ ⨆ a ∈ U₁, toCE a := le_iSup_of_le c₁ (le_iSup_of_le hc₁ le_rfl)
      have h₂ : toCE c₂ ≤ ⨆ b ∈ U₂, toCE b := le_iSup_of_le c₂ (le_iSup_of_le hc₂ le_rfl)
      exact inf_le_inf h₁ h₂
  rw [heq]
  exact isOpen_iSup_of_directed hUne hUdir

/-- In a meet-semilattice `A`, the binary meet of two closed elements is closed. -/
theorem IsClosed.inf {k₁ k₂ : CanonicalExtension A}
    (hk₁ : IsClosed k₁) (hk₂ : IsClosed k₂) : IsClosed (k₁ ⊓ k₂) := by
  rcases isClosed_iff_exists_directed.mp hk₁ with ⟨D₁, h1ne, h1dir, rfl⟩
  rcases isClosed_iff_exists_directed.mp hk₂ with ⟨D₂, h2ne, h2dir, rfl⟩
  let D : Set A := {x | ∃ c₁ ∈ D₁, ∃ c₂ ∈ D₂, x = c₁ ⊓ c₂}
  have hDne : D.Nonempty :=
    let ⟨c₁, h₁⟩ := h1ne; let ⟨c₂, h₂⟩ := h2ne
    ⟨c₁ ⊓ c₂, c₁, h₁, c₂, h₂, rfl⟩
  have hDdir : DirectedOn (· ≥ ·) D := by
    rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩ _ ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    obtain ⟨e₁, he₁, hec₁, hed₁⟩ := h1dir c₁ hc₁ d₁ hd₁
    obtain ⟨e₂, he₂, hec₂, hed₂⟩ := h2dir c₂ hc₂ d₂ hd₂
    exact ⟨e₁ ⊓ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, inf_le_inf hec₁ hec₂, inf_le_inf hed₁ hed₂⟩
  have heq : (⨅ a ∈ D₁, toCE a) ⊓ (⨅ b ∈ D₂, toCE b) = ⨅ x ∈ D, toCE x := by
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ ?_
      rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      rw [toCE_inf]
      exact inf_le_inf (iInf₂_le c₁ hc₁) (iInf₂_le c₂ hc₂)
    · refine le_inf (le_iInf₂ fun c₁ hc₁ ↦ ?_) (le_iInf₂ fun c₂ hc₂ ↦ ?_)
      · obtain ⟨d₂, hd₂⟩ := h2ne
        exact (iInf₂_le (c₁ ⊓ d₂) ⟨c₁, hc₁, d₂, hd₂, rfl⟩).trans (toCE_mono inf_le_left)
      · obtain ⟨d₁, hd₁⟩ := h1ne
        exact (iInf₂_le (d₁ ⊓ c₂) ⟨d₁, hd₁, c₂, hc₂, rfl⟩).trans (toCE_mono inf_le_right)
  rw [heq]
  exact isClosed_iInf_of_directed hDne hDdir

/-- Binary compactness on meets of closed elements: in a meet-semilattice, if `k₁, k₂` are closed
and `o` is open, then `k₁ ⊓ k₂ ≤ o` iff
`∃ a₁ a₂, k₁ ≤ toCE a₁ ∧ k₂ ≤ toCE a₂ ∧ toCE (a₁ ⊓ a₂) ≤ o`. -/
theorem inf_isClosed_le_isOpen_iff {k₁ k₂ o : CanonicalExtension A}
    (hk₁ : IsClosed k₁) (hk₂ : IsClosed k₂) (ho : IsOpen o) :
    k₁ ⊓ k₂ ≤ o ↔ ∃ a₁ a₂ : A, k₁ ≤ toCE a₁ ∧ k₂ ≤ toCE a₂ ∧ toCE (a₁ ⊓ a₂) ≤ o := by
  refine ⟨fun h ↦ ?_, fun ⟨a₁, a₂, ha₁, ha₂, ha⟩ ↦ ?_⟩
  · rcases hk₁ with ⟨F₁, rfl⟩
    rcases hk₂ with ⟨F₂, rfl⟩
    let D : Set A := {x : A | ∃ c₁ ∈ F₁, ∃ c₂ ∈ F₂, x = c₁ ⊓ c₂}
    have hinf_eq : closedOfFilter F₁ ⊓ closedOfFilter F₂ = ⨅ x ∈ D, toCE x := by
      rw [closedOfFilter_eq_iInf F₁, closedOfFilter_eq_iInf F₂]
      refine le_antisymm (le_iInf₂ ?_) (le_inf ?_ ?_)
      · rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
        rw [toCE_inf]; exact inf_le_inf (iInf₂_le c₁ hc₁) (iInf₂_le c₂ hc₂)
      · refine le_iInf₂ fun c₁ hc₁ ↦ ?_
        obtain ⟨d₂, hd₂⟩ := F₂.nonempty
        exact (iInf₂_le (c₁ ⊓ d₂) ⟨c₁, hc₁, d₂, hd₂, rfl⟩).trans (toCE_mono inf_le_left)
      · refine le_iInf₂ fun c₂ hc₂ ↦ ?_
        obtain ⟨d₁, hd₁⟩ := F₁.nonempty
        exact (iInf₂_le (d₁ ⊓ c₂) ⟨d₁, hd₁, c₂, hc₂, rfl⟩).trans (toCE_mono inf_le_right)
    have hDne : D.Nonempty :=
      let ⟨c₁, hc₁⟩ := F₁.nonempty; let ⟨c₂, hc₂⟩ := F₂.nonempty
      ⟨c₁ ⊓ c₂, c₁, hc₁, c₂, hc₂, rfl⟩
    have hDdir : DirectedOn (· ≥ ·) D := by
      rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩ _ ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      obtain ⟨e₁, he₁, hec₁, hed₁⟩ := F₁.directed c₁ hc₁ d₁ hd₁
      obtain ⟨e₂, he₂, hec₂, hed₂⟩ := F₂.directed c₂ hc₂ d₂ hd₂
      exact ⟨e₁ ⊓ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, inf_le_inf hec₁ hec₂, inf_le_inf hed₁ hed₂⟩
    rw [hinf_eq] at h
    obtain ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, hxo⟩ := (ho.iInf_le_of_directed hDne hDdir).mp h
    exact ⟨a₁, a₂, closedOfFilter_le_toCE_iff.mpr ha₁, closedOfFilter_le_toCE_iff.mpr ha₂, hxo⟩
  · exact (inf_le_inf ha₁ ha₂).trans (by rw [← toCE_inf]; exact ha)

end ClosureInf

section ClosureArbitraryInf

variable {A : Type u} [SemilatticeInf A] [OrderTop A]

/-- In a meet-semilattice with top, the meet of an arbitrary family of closed elements is closed.
-/
theorem isClosed_sInf {K : Set (CanonicalExtension A)}
    (hK : ∀ k ∈ K, IsClosed k) : IsClosed (sInf K) := by
  classical
  let S : Set A := {a : A | ∃ k ∈ K, k ≤ toCE a}
  let D : Set A := {x : A | ∃ s : Finset A, (↑s : Set A) ⊆ S ∧ x = s.inf id}
  have hDne : D.Nonempty := ⟨⊤, ∅, by simp, by simp⟩
  have hDdir : DirectedOn (· ≥ ·) D := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    refine ⟨(s₁ ∪ s₂).inf id, ⟨s₁ ∪ s₂, ?_, rfl⟩, ?_, ?_⟩
    · intro x hx
      rw [Finset.coe_union, Set.mem_union] at hx
      exact hx.elim (fun h ↦ hs₁ h) (fun h ↦ hs₂ h)
    · exact Finset.inf_mono Finset.subset_union_left
    · exact Finset.inf_mono Finset.subset_union_right
  have heq : sInf K = ⨅ x ∈ D, toCE x := by
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ ?_
      rintro _ ⟨s, hs, rfl⟩
      induction s using Finset.induction_on with
      | empty => simp only [Finset.inf_empty, toCE_top, le_top]
      | @insert a s _ ih =>
        rw [Finset.coe_insert, Set.insert_subset_iff] at hs
        rw [Finset.inf_insert, id_eq, toCE_inf]
        obtain ⟨k, hkK, hka⟩ := hs.1
        exact le_inf ((sInf_le hkK).trans hka) (ih hs.2)
    · refine le_sInf fun k hkK ↦ ?_
      obtain ⟨F, rfl⟩ := hK k hkK
      rw [closedOfFilter_eq_iInf]
      refine le_iInf₂ fun a haF ↦ ?_
      refine iInf₂_le a ⟨{a}, ?_, by simp⟩
      intro x hx
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨closedOfFilter F, hkK, closedOfFilter_le_toCE_iff.mpr haF⟩
  rw [heq]
  exact isClosed_iInf_of_directed hDne hDdir

/-- In a meet-semilattice with top, the closure `closure u` is always closed. -/
@[simp]
theorem isClosed_closure (u : CanonicalExtension A) : IsClosed (closure u) := by
  rw [closure_def]
  exact isClosed_sInf fun _ hk ↦ hk.1

end ClosureArbitraryInf

section ClosureArbitrarySup

variable {A : Type u} [SemilatticeSup A] [OrderBot A]

/-- In a join-semilattice with bottom, the join of an arbitrary family of open elements is open.
-/
theorem isOpen_sSup {O : Set (CanonicalExtension A)}
    (hO : ∀ o ∈ O, IsOpen o) : IsOpen (sSup O) := by
  classical
  let S : Set A := {a : A | ∃ o ∈ O, toCE a ≤ o}
  let U : Set A := {x : A | ∃ s : Finset A, (↑s : Set A) ⊆ S ∧ x = s.sup id}
  have hUne : U.Nonempty := ⟨⊥, ∅, by simp, by simp⟩
  have hUdir : DirectedOn (· ≤ ·) U := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    refine ⟨(s₁ ∪ s₂).sup id, ⟨s₁ ∪ s₂, ?_, rfl⟩, ?_, ?_⟩
    · intro x hx
      rw [Finset.coe_union, Set.mem_union] at hx
      exact hx.elim (fun h ↦ hs₁ h) (fun h ↦ hs₂ h)
    · exact Finset.sup_mono Finset.subset_union_left
    · exact Finset.sup_mono Finset.subset_union_right
  have heq : sSup O = ⨆ x ∈ U, toCE x := by
    refine le_antisymm ?_ ?_
    · refine sSup_le fun o hoO ↦ ?_
      obtain ⟨I, rfl⟩ := hO o hoO
      rw [openOfIdeal_eq_iSup]
      refine iSup₂_le fun a haI ↦ ?_
      have haU : a ∈ U := ⟨{a}, fun x hx ↦ by
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨openOfIdeal I, hoO, toCE_le_openOfIdeal_iff.mpr haI⟩, by simp⟩
      exact le_iSup_of_le a (le_iSup_of_le haU le_rfl)
    · refine iSup₂_le ?_
      rintro _ ⟨s, hs, rfl⟩
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sup_empty, toCE_bot, bot_le]
      | @insert a s _ ih =>
        rw [Finset.coe_insert, Set.insert_subset_iff] at hs
        rw [Finset.sup_insert, id_eq, toCE_sup]
        obtain ⟨o, hoO, hao⟩ := hs.1
        exact sup_le (hao.trans (le_sSup hoO)) (ih hs.2)
  rw [heq]
  exact isOpen_iSup_of_directed hUne hUdir

/-- In a join-semilattice with bottom, the interior `interior u` is always open. -/
@[simp]
theorem isOpen_interior (u : CanonicalExtension A) : IsOpen (interior u) := by
  rw [interior_def]
  exact isOpen_sSup fun _ ho ↦ ho.1

end ClosureArbitrarySup

end Order.CanonicalExtension
