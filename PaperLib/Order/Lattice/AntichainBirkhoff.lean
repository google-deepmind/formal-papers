module

public import Mathlib.Order.Birkhoff

import Mathlib.Order.Minimal

/-!
# Birkhoff Ideal, Filter, and Antichain Representations

This module develops covering characterizations of meet-irreducible and join-irreducible elements
(`InfIrred`, `SupIrred`, `InfPrime`, `SupPrime`, `CovBy`), functoriality of irreducible subposets
under order isomorphisms (`OrderIso.infIrredCongr`, `OrderIso.supIrredCongr`), and Birkhoff's dual
`[Finite L]` order-filter, order-ideal, and minimal/maximal antichain representations for finite
distributive lattices (`OrderIso.upperSetInfIrredOfFinite`, `OrderIso.lowerSetSupIrredOfFinite`,
`meetIrreducibleAntichainEquiv`, `joinIrreducibleAntichainEquiv`).

## Main declarations

- `IsAtom.supIrred`, `IsCoatom.infIrred`, `covBy_iff_eq_bot_of_isAtom`,
  `covBy_iff_eq_top_of_isCoatom`: join-irreducibility of atoms, meet-irreducibility of coatoms, and
  unique cover characterizations for atoms and coatoms.
- `OrderIso.infIrredCongr`, `OrderIso.supIrredCongr`: canonical order isomorphisms on
  meet-irreducible and join-irreducible subposets induced by an order isomorphism of semilattices.
- `infIrred_iff_existsUnique_covBy`, `existsUnique_covBy_iff_supIrred`, `InfIrred.uniqueCover`,
  `SupIrred.uniqueCover`, `InfIrred.antichainCover`: equivalence between algebraic irreducibility
  and unique upper or lower covers in finite semilattices, together with the associated cover
  operators.
- `OrderIso.upperSetInfIrredOfFinite`, `OrderIso.lowerSetSupIrredOfFinite`,
  `meetIrreducibleAntichainEquiv`, `joinIrreducibleAntichainEquiv`,
  `existsUnique_antichain_infIrred_inf_eq`, `existsUnique_antichain_supIrred_sup_eq`: dual
  `[Finite L]` Birkhoff order-filter and order-ideal representations and canonical bijections with
  antichains of meet-irreducible and join-irreducible elements.

## References

* A. Mani, *On Deductive Systems of AC Semantics for Rough Sets*, arXiv:1610.02634 (2016)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section CoversAtomsAndCoatoms

/-- In a partially ordered set $L$ with least element $\bot$, an atom $a \in L$ has $\bot$ as its
unique lower cover ($x \lessdot a \iff x = \bot$). -/
@[simp, grind =] theorem covBy_iff_eq_bot_of_isAtom {L : Type*} [PartialOrder L] [OrderBot L]
    {a x : L} (ha : IsAtom a) : x ⋖ a ↔ x = ⊥ :=
  ⟨fun hxa ↦ ha.2 x hxa.lt, fun hx ↦ hx ▸ bot_covBy_iff.mpr ha⟩

/-- In a partially ordered set $L$ with greatest element $\top$, a coatom $c \in L$ has $\top$ as
its unique upper cover ($c \lessdot x \iff x = \top$). -/
@[simp, grind =] theorem covBy_iff_eq_top_of_isCoatom {L : Type*} [PartialOrder L] [OrderTop L]
    {c x : L} (hc : IsCoatom c) : c ⋖ x ↔ x = ⊤ :=
  ⟨fun hcx ↦ hc.2 x hcx.lt, fun hx ↦ hx ▸ covBy_top_iff.mpr hc⟩

/-- In a join-semilattice $L$ with least element $\bot$, every atom is join-irreducible. -/
theorem IsAtom.supIrred {L : Type*} [SemilatticeSup L] [OrderBot L] {a : L} (ha : IsAtom a) :
    SupIrred a := by
  refine ⟨not_isMin_iff_ne_bot.mpr ha.1, fun x y hxy ↦ ?_⟩
  rcases ha.le_iff.mp (hxy ▸ le_sup_left) with rfl | rfl
  · exact Or.inr ((bot_sup_eq y).symm.trans hxy)
  · exact Or.inl rfl

/-- In a meet-semilattice $L$ with greatest element $\top$, every coatom is meet-irreducible. -/
theorem IsCoatom.infIrred {L : Type*} [SemilatticeInf L] [OrderTop L] {c : L} (hc : IsCoatom c) :
    InfIrred c := by
  refine ⟨not_isMax_iff_ne_top.mpr hc.1, fun x y hxy ↦ ?_⟩
  rcases hc.le_iff.mp (hxy ▸ inf_le_left) with rfl | rfl
  · exact Or.inr ((top_inf_eq y).symm.trans hxy)
  · exact Or.inl rfl

end CoversAtomsAndCoatoms

section OrderIsoInfIrred

/-- Any order isomorphism $e : L_1 \simeq_{\mathrm{o}} L_2$ between meet-semilattices preserves and
reflects meet-irreducibility (`InfIrred`). -/
@[simp, grind =] theorem OrderIso.infIrred_iff {L₁ L₂ : Type*} [SemilatticeInf L₁]
    [SemilatticeInf L₂] (e : L₁ ≃o L₂) {x : L₁} : InfIrred (e x) ↔ InfIrred x := by
  refine ⟨fun h ↦ ⟨fun hmax ↦ h.not_isMax fun y hy ↦ by
      obtain ⟨w, rfl⟩ := e.surjective y; exact e.le_iff_le.mpr (hmax (e.le_iff_le.mp hy)),
    fun a b hab ↦ (h.2 (by rw [← map_inf, hab])).imp (fun h1 ↦ e.injective h1)
      (fun h2 ↦ e.injective h2)⟩,
    fun h ↦ ⟨fun hmax ↦ h.not_isMax fun w hw ↦ e.le_iff_le.mp (hmax (e.le_iff_le.mpr hw)),
      fun a b hab ↦ ?_⟩⟩
  have hpre : e.symm a ⊓ e.symm b = x :=
    e.injective (by rw [map_inf, e.apply_symm_apply, e.apply_symm_apply, hab])
  exact (h.2 hpre).imp (fun h1 ↦ e.symm.injective (h1.trans (e.symm_apply_apply _).symm))
    (fun h2 ↦ e.symm.injective (h2.trans (e.symm_apply_apply _).symm))

/-- An order isomorphism $e : L_1 \simeq_{\mathrm{o}} L_2$ between meet-semilattices restricts to a
canonical order isomorphism between their subtypes of meet-irreducible elements. -/
def OrderIso.infIrredCongr {L₁ L₂ : Type*} [SemilatticeInf L₁] [SemilatticeInf L₂]
    (e : L₁ ≃o L₂) : {x : L₁ // InfIrred x} ≃o {y : L₂ // InfIrred y} where
  toFun x := ⟨e x.val, e.infIrred_iff.mpr x.property⟩
  invFun y := ⟨e.symm y.val, e.symm.infIrred_iff.mpr y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.le_iff_le

/-- Definitional unfolding of `OrderIso.infIrredCongr`. -/
lemma OrderIso.infIrredCongr_def {L₁ L₂ : Type*} [SemilatticeInf L₁] [SemilatticeInf L₂]
    (e : L₁ ≃o L₂) : e.infIrredCongr = ⟨⟨fun x ↦ ⟨e x.val, e.infIrred_iff.mpr x.property⟩,
      fun y ↦ ⟨e.symm y.val, e.symm.infIrred_iff.mpr y.property⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply x.val),
      fun y ↦ Subtype.ext (e.apply_symm_apply y.val)⟩, e.le_iff_le⟩ := rfl

/-- Symmetry compatibility for `OrderIso.infIrredCongr`. -/
lemma OrderIso.infIrredCongr_symm {L₁ L₂ : Type*} [SemilatticeInf L₁] [SemilatticeInf L₂]
    (e : L₁ ≃o L₂) : e.infIrredCongr.symm = e.symm.infIrredCongr := rfl

/-- Underlying value of `OrderIso.infIrredCongr e` at a meet-irreducible element $x$. -/
@[simp, grind =] theorem OrderIso.coe_infIrredCongr_apply {L₁ L₂ : Type*} [SemilatticeInf L₁]
    [SemilatticeInf L₂] (e : L₁ ≃o L₂) (x : {x : L₁ // InfIrred x}) :
    (e.infIrredCongr x : L₂) = e x.val := rfl

/-- Underlying value of `(OrderIso.infIrredCongr e).symm` at a meet-irreducible element $y$. -/
@[simp, grind =] theorem OrderIso.coe_infIrredCongr_symm_apply {L₁ L₂ : Type*} [SemilatticeInf L₁]
    [SemilatticeInf L₂] (e : L₁ ≃o L₂) (y : {y : L₂ // InfIrred y}) :
    (e.infIrredCongr.symm y : L₁) = e.symm y.val := rfl

/-- `OrderIso.infIrredCongr` preserves the identity order isomorphism. -/
@[simp, grind =] theorem OrderIso.infIrredCongr_refl (L : Type*) [SemilatticeInf L] :
    (OrderIso.refl L).infIrredCongr = OrderIso.refl {x : L // InfIrred x} := by ext x; rfl

/-- `OrderIso.infIrredCongr` commutes with composition of order isomorphisms. -/
@[simp, grind =] theorem OrderIso.infIrredCongr_trans {L₁ L₂ L₃ : Type*} [SemilatticeInf L₁]
    [SemilatticeInf L₂] [SemilatticeInf L₃] (e₁ : L₁ ≃o L₂) (e₂ : L₂ ≃o L₃) :
    (e₁.trans e₂).infIrredCongr = e₁.infIrredCongr.trans e₂.infIrredCongr := by ext x; rfl

end OrderIsoInfIrred

section OrderIsoSupIrred

/-- Any order isomorphism $e : L_1 \simeq_{\mathrm{o}} L_2$ between join-semilattices preserves and
reflects join-irreducibility (`SupIrred`). -/
@[simp, grind =] theorem OrderIso.supIrred_iff {L₁ L₂ : Type*} [SemilatticeSup L₁]
    [SemilatticeSup L₂] (e : L₁ ≃o L₂) {x : L₁} : SupIrred (e x) ↔ SupIrred x := by
  refine ⟨fun ⟨hmin, hsup⟩ ↦ ⟨fun hx ↦ hmin fun y hy ↦ ?_, fun a b hab ↦ ?_⟩,
    fun ⟨hmin, hsup⟩ ↦ ⟨fun hx ↦ hmin fun y hy ↦ e.le_iff_le.mp (hx (e.le_iff_le.mpr hy)),
      fun a b hab ↦ ?_⟩⟩
  · have hy' : e (e.symm y) ≤ e x := by simpa only [e.apply_symm_apply] using hy
    simpa only [e.apply_symm_apply] using e.le_iff_le.mpr (hx (e.le_iff_le.mp hy'))
  · exact (hsup (by rw [← e.map_sup, hab])).imp (fun h ↦ e.injective h) (fun h ↦ e.injective h)
  · have hab' : e.symm a ⊔ e.symm b = x := by rw [← e.symm.map_sup, hab, e.symm_apply_apply]
    exact (hsup hab').imp (fun h ↦ by simpa only [e.apply_symm_apply] using congr_arg e h)
      (fun h ↦ by simpa only [e.apply_symm_apply] using congr_arg e h)

/-- An order isomorphism $e : L_1 \simeq_{\mathrm{o}} L_2$ between join-semilattices restricts to a
canonical order isomorphism between their subtypes of join-irreducible elements. -/
def OrderIso.supIrredCongr {L₁ L₂ : Type*} [SemilatticeSup L₁] [SemilatticeSup L₂]
    (e : L₁ ≃o L₂) : {x : L₁ // SupIrred x} ≃o {y : L₂ // SupIrred y} where
  toFun x := ⟨e x.val, e.supIrred_iff.mpr x.property⟩
  invFun y := ⟨e.symm y.val, e.symm.supIrred_iff.mpr y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.le_iff_le

/-- Definitional unfolding of `OrderIso.supIrredCongr`. -/
lemma OrderIso.supIrredCongr_def {L₁ L₂ : Type*} [SemilatticeSup L₁] [SemilatticeSup L₂]
    (e : L₁ ≃o L₂) : e.supIrredCongr = ⟨⟨fun x ↦ ⟨e x.val, e.supIrred_iff.mpr x.property⟩,
      fun y ↦ ⟨e.symm y.val, e.symm.supIrred_iff.mpr y.property⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply x.val),
      fun y ↦ Subtype.ext (e.apply_symm_apply y.val)⟩, e.le_iff_le⟩ := rfl

/-- Symmetry compatibility for `OrderIso.supIrredCongr`. -/
lemma OrderIso.supIrredCongr_symm {L₁ L₂ : Type*} [SemilatticeSup L₁] [SemilatticeSup L₂]
    (e : L₁ ≃o L₂) : e.supIrredCongr.symm = e.symm.supIrredCongr := rfl

/-- Underlying value of `OrderIso.supIrredCongr e` at a join-irreducible element $x$. -/
@[simp, grind =] theorem OrderIso.coe_supIrredCongr_apply {L₁ L₂ : Type*} [SemilatticeSup L₁]
    [SemilatticeSup L₂] (e : L₁ ≃o L₂) (x : {x : L₁ // SupIrred x}) :
    (e.supIrredCongr x : L₂) = e x.val := rfl

/-- Underlying value of `(OrderIso.supIrredCongr e).symm` at a join-irreducible element $y$. -/
@[simp, grind =] theorem OrderIso.coe_supIrredCongr_symm_apply {L₁ L₂ : Type*} [SemilatticeSup L₁]
    [SemilatticeSup L₂] (e : L₁ ≃o L₂) (y : {y : L₂ // SupIrred y}) :
    (e.supIrredCongr.symm y : L₁) = e.symm y.val := rfl

/-- `OrderIso.supIrredCongr` preserves the identity order isomorphism. -/
@[simp, grind =] theorem OrderIso.supIrredCongr_refl (L : Type*) [SemilatticeSup L] :
    (OrderIso.refl L).supIrredCongr = OrderIso.refl {x : L // SupIrred x} := by ext x; rfl

/-- `OrderIso.supIrredCongr` commutes with composition of order isomorphisms. -/
@[simp, grind =] theorem OrderIso.supIrredCongr_trans {L₁ L₂ L₃ : Type*} [SemilatticeSup L₁]
    [SemilatticeSup L₂] [SemilatticeSup L₃] (e₁ : L₁ ≃o L₂) (e₂ : L₂ ≃o L₃) :
    (e₁.trans e₂).supIrredCongr = e₁.supIrredCongr.trans e₂.supIrredCongr := by ext x; rfl

end OrderIsoSupIrred

section SemilatticeMeetIrreducibles

variable {L : Type*} [SemilatticeInf L]

/-- In a meet-semilattice $L$ with greatest element $\top$, an element $M \in L$ is
meet-irreducible (`InfIrred M`) if and only if $M \neq \top$ and
$x \sqcap y = M \implies x = M \lor y = M$ for all $x, y \in L$. -/
@[grind =] theorem infIrred_iff_ne_top_and_forall [OrderTop L] {M : L} :
    InfIrred M ↔ M ≠ ⊤ ∧ ∀ x y : L, x ⊓ y = M → x = M ∨ y = M :=
  ⟨fun h ↦ ⟨not_isMax_iff_ne_top.mp h.1, @h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨not_isMax_iff_ne_top.mpr h1, h2⟩⟩

/-- In a finite meet-semilattice $L$, an element $M \in L$ is meet-irreducible (`InfIrred M`) if
and only if $M$ has a unique upper cover ($\exists! c \in L,\; M \lessdot c$). -/
theorem infIrred_iff_existsUnique_covBy [Finite L] {M : L} : InfIrred M ↔ ∃! c : L, M ⋖ c := by
  refine ⟨fun hM ↦ ?_, fun ⟨c, hMc, hc_uniq⟩ ↦ ?_⟩
  · obtain ⟨z, hMz⟩ := not_isMax_iff.mp hM.not_isMax
    obtain ⟨c, hMc, -⟩ := exists_covBy_le_of_lt hMz
    refine ⟨c, hMc, fun d hMd ↦ ?_⟩
    rcases hMc.eq_or_eq (le_inf hMd.le hMc.le) inf_le_right with h_eq_M | h_eq_c
    · rcases hM.2 h_eq_M with rfl | rfl
      · exact False.elim (hMd.lt.ne rfl)
      · exact False.elim (hMc.lt.ne rfl)
    · rcases hMd.eq_or_eq hMc.le (h_eq_c ▸ inf_le_left) with rfl | h_eq_d
      · exact False.elim (hMc.lt.ne rfl)
      · exact h_eq_d.symm
  · refine ⟨not_isMax_iff.mpr ⟨c, hMc.lt⟩, fun x y hxy ↦ ?_⟩
    by_contra! hne
    obtain ⟨cx, hMcx, hcx_le⟩ :=
      exists_covBy_le_of_lt (lt_of_le_of_ne (hxy ▸ inf_le_left) hne.1.symm)
    obtain ⟨cy, hMcy, hcy_le⟩ :=
      exists_covBy_le_of_lt (lt_of_le_of_ne (hxy ▸ inf_le_right) hne.2.symm)
    rw [hc_uniq cx hMcx] at hcx_le; rw [hc_uniq cy hMcy] at hcy_le
    exact hMc.lt.not_ge (hxy ▸ le_inf hcx_le hcy_le)

/-- For a meet-irreducible element $P$ of a finite meet-semilattice $L$, `InfIrred.uniqueCover`
denotes the unique element $c_P \in L$ satisfying $P \lessdot c_P$. -/
noncomputable def InfIrred.uniqueCover [Finite L] {P : L} (hP : InfIrred P) : L :=
  (infIrred_iff_existsUnique_covBy.mp hP).choose

/-- Definitional unfolding of `InfIrred.uniqueCover`. -/
lemma InfIrred.uniqueCover_def [Finite L] {P : L} (hP : InfIrred P) :
    hP.uniqueCover = (infIrred_iff_existsUnique_covBy.mp hP).choose := rfl

/-- For any meet-irreducible element $P$ of a finite meet-semilattice $L$, its unique upper cover
$c_P$ (`InfIrred.uniqueCover`) covers $P$ ($P \lessdot c_P$). -/
@[simp] theorem InfIrred.covBy_uniqueCover [Finite L] {P : L} (hP : InfIrred P) :
    P ⋖ hP.uniqueCover := (infIrred_iff_existsUnique_covBy.mp hP).choose_spec.1

/-- Any upper cover $c$ of a meet-irreducible element $P$ in a finite meet-semilattice $L$ equals
its unique upper cover $c_P$ (`InfIrred.uniqueCover`). -/
theorem InfIrred.eq_uniqueCover_of_covBy [Finite L] {P c : L} (hP : InfIrred P) (hc : P ⋖ c) :
    c = hP.uniqueCover := (infIrred_iff_existsUnique_covBy.mp hP).choose_spec.2 c hc

/-- For a meet-irreducible element $P$ of a finite meet-semilattice $L$ and any $c \in L$, the
unique upper cover $c_P$ (`InfIrred.uniqueCover`) equals $c$ if and only if $P \lessdot c$. -/
theorem InfIrred.uniqueCover_eq_iff_covBy [Finite L] {P c : L} (hP : InfIrred P) :
    hP.uniqueCover = c ↔ P ⋖ c :=
  ⟨fun h ↦ h ▸ hP.covBy_uniqueCover, fun hc ↦ (hP.eq_uniqueCover_of_covBy hc).symm⟩

/-- For a meet-irreducible element $P$ of a finite meet-semilattice $L$ and any $x \in L$,
$P < x$ holds if and only if $c_P \le x$, where $c_P$ is `InfIrred.uniqueCover`. -/
theorem InfIrred.lt_iff_uniqueCover_le [Finite L] {P x : L} (hP : InfIrred P) :
    P < x ↔ hP.uniqueCover ≤ x := by
  refine ⟨fun hPx ↦ ?_, fun hle ↦ hP.covBy_uniqueCover.lt.trans_le hle⟩
  obtain ⟨d, hPd, hdx⟩ := exists_covBy_le_of_lt hPx; exact (hP.eq_uniqueCover_of_covBy hPd) ▸ hdx

/-- Given a meet-irreducible element $P$ of a finite meet-semilattice $L$ with greatest element
$\top$ and a finite subset $A \subseteq L$, `InfIrred.antichainCover` defines the associated cover
candidate $O_P(A) = c_P \sqcap \inf(A \setminus \{P\})$. -/
noncomputable def InfIrred.antichainCover [OrderTop L] [Finite L] {P : L} (hP : InfIrred P)
    (A : Finset L) : L :=
  let _ : DecidableEq L := Classical.decEq L
  hP.uniqueCover ⊓ (A.erase P).inf id

/-- Definitional unfolding of `InfIrred.antichainCover`. -/
lemma InfIrred.antichainCover_def [OrderTop L] [Finite L] {P : L} (hP : InfIrred P)
    (A : Finset L) : hP.antichainCover A =
      (let _ : DecidableEq L := Classical.decEq L; hP.uniqueCover ⊓ (A.erase P).inf id) := rfl

/-- Explicit formula $O_P(A) = c_P \sqcap \inf(A \setminus \{P\})$ for `InfIrred.antichainCover`
in a finite meet-semilattice $L$ with greatest element $\top$ and decidable equality. -/
theorem InfIrred.antichainCover_eq [OrderTop L] [Finite L] [DecidableEq L] {P : L}
    (hP : InfIrred P) (A : Finset L) :
    hP.antichainCover A = hP.uniqueCover ⊓ (A.erase P).inf id := by
  rw [InfIrred.antichainCover_def]; dsimp only; congr 3; exact Subsingleton.elim _ _

/-- On the empty set, `InfIrred.antichainCover` simplifies to `InfIrred.uniqueCover`. -/
@[simp, grind =] lemma InfIrred.antichainCover_empty [OrderTop L] [Finite L] {P : L}
    (hP : InfIrred P) : hP.antichainCover ∅ = hP.uniqueCover := by
  classical rw [hP.antichainCover_eq, Finset.erase_empty, Finset.inf_empty, inf_top_eq]

/-- On the singleton `{P}`, `InfIrred.antichainCover` simplifies to `InfIrred.uniqueCover`. -/
@[simp, grind =] lemma InfIrred.antichainCover_singleton [OrderTop L] [Finite L] {P : L}
    (hP : InfIrred P) : hP.antichainCover {P} = hP.uniqueCover := by
  classical rw [hP.antichainCover_eq, Finset.erase_singleton, Finset.inf_empty, inf_top_eq]

end SemilatticeMeetIrreducibles

section SemilatticeJoinIrreducibles

variable {L : Type*} [SemilatticeSup L]

/-- In a join-semilattice $L$ with least element $\bot$, an element $J \in L$ is
join-irreducible (`SupIrred J`) if and only if $J \neq \bot$ and
$x \sqcup y = J \implies x = J \lor y = J$ for all $x, y \in L$. -/
@[grind =] theorem supIrred_iff_ne_bot_and_forall [OrderBot L] {J : L} :
    SupIrred J ↔ J ≠ ⊥ ∧ ∀ x y : L, x ⊔ y = J → x = J ∨ y = J :=
  ⟨fun h ↦ ⟨not_isMin_iff_ne_bot.mp h.1, @h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨not_isMin_iff_ne_bot.mpr h1, h2⟩⟩

/-- In a finite join-semilattice $L$, an element $J \in L$ covers a unique element
($\exists! d \in L,\; d \lessdot J$) if and only if $J$ is join-irreducible (`SupIrred J`). -/
theorem existsUnique_covBy_iff_supIrred [Finite L] {J : L} : (∃! d : L, d ⋖ J) ↔ SupIrred J := by
  rw [← infIrred_toDual, infIrred_iff_existsUnique_covBy]
  refine ⟨fun ⟨d, hd, huniq⟩ ↦ ⟨OrderDual.toDual d, toDual_covBy_toDual_iff.mpr hd, fun c hc ↦ ?_⟩,
    fun ⟨c, hc, huniq⟩ ↦ ⟨OrderDual.ofDual c, ofDual_covBy_ofDual_iff.mpr hc, fun d hd ↦ ?_⟩⟩
  · exact OrderDual.ofDual.injective (huniq (OrderDual.ofDual c) (ofDual_covBy_ofDual_iff.mpr hc))
  · exact OrderDual.toDual.injective (huniq (OrderDual.toDual d) (toDual_covBy_toDual_iff.mpr hd))

/-- Every join-irreducible element $J$ of a finite join-semilattice $L$ covers a unique element. -/
theorem SupIrred.existsUnique_covBy [Finite L] {J : L} (hJ : SupIrred J) : ∃! d : L, d ⋖ J :=
  existsUnique_covBy_iff_supIrred.mpr hJ

/-- For a join-irreducible element $J$ of a finite join-semilattice $L$, `SupIrred.uniqueCover`
denotes the unique element $d_J \in L$ satisfying $d_J \lessdot J$. -/
noncomputable def SupIrred.uniqueCover [Finite L] {J : L} (hJ : SupIrred J) : L :=
  hJ.existsUnique_covBy.choose

/-- Definitional unfolding of `SupIrred.uniqueCover`. -/
lemma SupIrred.uniqueCover_def [Finite L] {J : L} (hJ : SupIrred J) :
    hJ.uniqueCover = hJ.existsUnique_covBy.choose := rfl

/-- For any join-irreducible element $J$ of a finite join-semilattice $L$, its unique lower cover
$d_J$ (`SupIrred.uniqueCover`) is covered by $J$ ($d_J \lessdot J$). -/
@[simp] theorem SupIrred.uniqueCover_covBy [Finite L] {J : L} (hJ : SupIrred J) :
    hJ.uniqueCover ⋖ J := hJ.existsUnique_covBy.choose_spec.1

/-- Any lower cover $d$ of a join-irreducible element $J$ in a finite join-semilattice $L$ equals
its unique lower cover $d_J$ (`SupIrred.uniqueCover`). -/
theorem SupIrred.eq_uniqueCover_of_covBy [Finite L] {J d : L} (hJ : SupIrred J) (hd : d ⋖ J) :
    d = hJ.uniqueCover := hJ.existsUnique_covBy.choose_spec.2 d hd

/-- For a join-irreducible element $J$ of a finite join-semilattice $L$ and any $d \in L$, the
unique lower cover $d_J$ (`SupIrred.uniqueCover`) equals $d$ if and only if $d \lessdot J$. -/
theorem SupIrred.uniqueCover_eq_iff_covBy [Finite L] {J d : L} (hJ : SupIrred J) :
    hJ.uniqueCover = d ↔ d ⋖ J :=
  ⟨fun h ↦ h ▸ hJ.uniqueCover_covBy, fun hd ↦ (hJ.eq_uniqueCover_of_covBy hd).symm⟩

/-- For a join-irreducible element $J$ of a finite join-semilattice $L$ and any $x \in L$,
$x < J$ holds if and only if $x \le d_J$, where $d_J$ is `SupIrred.uniqueCover`. -/
theorem SupIrred.lt_iff_le_uniqueCover [Finite L] {J x : L} (hJ : SupIrred J) :
    x < J ↔ x ≤ hJ.uniqueCover := by
  refine ⟨fun hxJ ↦ ?_, fun hle ↦ hle.trans_lt hJ.uniqueCover_covBy.lt⟩
  obtain ⟨d, hxd, hdJ⟩ := exists_le_covBy_of_lt hxJ; exact (hJ.eq_uniqueCover_of_covBy hdJ) ▸ hxd

end SemilatticeJoinIrreducibles

section DistributiveLatticePrimality

variable {L : Type*} [DistribLattice L]

/-- In a distributive lattice $L$ with greatest element $\top$, an element $M \in L$ is
meet-irreducible if and only if $M \neq \top$ and $x \sqcap y \le M \implies x \le M \lor y \le M$
for all $x, y \in L$. -/
@[grind =] theorem infIrred_iff_ne_top_and_inf_le_or [OrderTop L] {M : L} :
    InfIrred M ↔ M ≠ ⊤ ∧ ∀ x y : L, x ⊓ y ≤ M → x ≤ M ∨ y ≤ M := by
  rw [← infPrime_iff_infIrred]
  exact ⟨fun h ↦ ⟨not_isMax_iff_ne_top.mp h.1, @h.2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨not_isMax_iff_ne_top.mpr h1, h2⟩⟩

/-- In a distributive lattice $L$ with greatest element $\top$, for any meet-irreducible element
$M \in L$ and any finite subset $A \subseteq L$, $\inf A \le M$ holds if and only if $P \le M$ for
some $P \in A$. -/
theorem InfIrred.finset_inf_le_iff [OrderTop L] {M : L} (hM : InfIrred M) {A : Finset L} :
    A.inf id ≤ M ↔ ∃ P ∈ A, P ≤ M := hM.infPrime.finset_inf_le

/-- In a distributive lattice $L$ with least element $\bot$, an element $J \in L$ is
join-irreducible if and only if $J \neq \bot$ and $J \le x \sqcup y \implies J \le x \lor J \le y$
for all $x, y \in L$. -/
@[grind =] theorem supIrred_iff_ne_bot_and_le_sup_or [OrderBot L] {J : L} :
    SupIrred J ↔ J ≠ ⊥ ∧ ∀ x y : L, J ≤ x ⊔ y → J ≤ x ∨ J ≤ y := by
  rw [← supPrime_iff_supIrred]
  exact ⟨fun h ↦ ⟨not_isMin_iff_ne_bot.mp h.1, @h.2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨not_isMin_iff_ne_bot.mpr h1, h2⟩⟩

/-- In a distributive lattice $L$ with least element $\bot$, for any join-irreducible element
$J \in L$ and any finite subset $A \subseteq L$, $J \le \sup A$ holds if and only if $J \le P$ for
some $P \in A$. -/
theorem SupIrred.le_finset_sup_iff [OrderBot L] {J : L} (hJ : SupIrred J) {A : Finset L} :
    J ≤ A.sup id ↔ ∃ P ∈ A, J ≤ P := hJ.supPrime.le_finset_sup

/-- In a finite distributive lattice $L$ with greatest element $\top$, $x \le y$ holds if and only
if every meet-irreducible element $M \ge y$ satisfies $x \le M$. -/
theorem le_iff_forall_infIrred [OrderTop L] [Finite L] {x y : L} :
    x ≤ y ↔ ∀ M : L, InfIrred M → y ≤ M → x ≤ M := by
  refine ⟨fun hxy _ _ hyM ↦ hxy.trans hyM, fun h ↦ ?_⟩
  obtain ⟨s, rfl, hs⟩ := exists_infIrred_decomposition y
  exact Finset.le_inf fun M hMs ↦ h M (hs hMs) (Finset.inf_le (f := id) hMs)

/-- In a finite distributive lattice $L$ with least element $\bot$, $x \le y$ holds if and only if
every join-irreducible element $J \le x$ satisfies $J \le y$. -/
theorem le_iff_forall_supIrred [OrderBot L] [Finite L] {x y : L} :
    x ≤ y ↔ ∀ J : L, SupIrred J → J ≤ x → J ≤ y := by
  refine ⟨fun hxy _ _ hJx ↦ hJx.trans hxy, fun h ↦ ?_⟩
  obtain ⟨s, rfl, hs⟩ := exists_supIrred_decomposition x
  exact Finset.sup_le fun J hJs ↦ h J (hs hJs) (Finset.le_sup (f := id) hJs)

end DistributiveLatticePrimality

section BirkhoffAntichainRepresentation

/-- Canonical order isomorphism identifying the dual lower-set lattice of join-irreducibles of
$L^{\mathrm{op}}$ with the upper-set lattice of meet-irreducibles of $L$. -/
def lowerSetSupIrredDualOrderIsoUpperSetInfIrred (L : Type*) [SemilatticeInf L] :
    (LowerSet {a : Lᵒᵈ // SupIrred a})ᵒᵈ ≃o UpperSet {a : L // InfIrred a} where
  toFun I :=
    ⟨{M | (⟨OrderDual.toDual M.val, supIrred_toDual.mpr M.property⟩ : {a : Lᵒᵈ // SupIrred a}) ∈
        OrderDual.ofDual I}, fun _ _ hxy hx ↦ (OrderDual.ofDual I).lower hxy hx⟩
  invFun U := OrderDual.toDual
    ⟨{M | (⟨OrderDual.ofDual M.val, supIrred_toDual.mp M.property⟩ : {a : L // InfIrred a}) ∈ U},
      fun _ _ hxy hx ↦ U.upper hxy hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h a ha ↦ h (a := ⟨OrderDual.ofDual a.val, supIrred_toDual.mp a.property⟩) ha,
    fun h _ hM ↦ h hM⟩

/-- Definitional unfolding of `lowerSetSupIrredDualOrderIsoUpperSetInfIrred`. -/
lemma lowerSetSupIrredDualOrderIsoUpperSetInfIrred_def (L : Type*) [SemilatticeInf L] :
    lowerSetSupIrredDualOrderIsoUpperSetInfIrred L =
      ⟨⟨fun I ↦ ⟨{M | (⟨OrderDual.toDual M.val, supIrred_toDual.mpr M.property⟩ :
          {a : Lᵒᵈ // SupIrred a}) ∈ OrderDual.ofDual I},
          fun _ _ hxy hx ↦ (OrderDual.ofDual I).lower hxy hx⟩,
        fun U ↦ OrderDual.toDual
          ⟨{M | (⟨OrderDual.ofDual M.val,
            supIrred_toDual.mp M.property⟩ : {a : L // InfIrred a}) ∈ U},
            fun _ _ hxy hx ↦ U.upper hxy hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        ⟨fun h a ha ↦ h (a := ⟨OrderDual.ofDual a.val, supIrred_toDual.mp a.property⟩) ha,
          fun h _ hM ↦ h hM⟩⟩ := rfl

/-- Membership characterization for `lowerSetSupIrredDualOrderIsoUpperSetInfIrred L I`. -/
@[simp, grind =] lemma mem_lowerSetSupIrredDualOrderIsoUpperSetInfIrred_iff {L : Type*}
    [SemilatticeInf L] (I : (LowerSet {a : Lᵒᵈ // SupIrred a})ᵒᵈ) (M : {a : L // InfIrred a}) :
    M ∈ lowerSetSupIrredDualOrderIsoUpperSetInfIrred L I ↔
      (⟨OrderDual.toDual M.val, supIrred_toDual.mpr M.property⟩ : {a : Lᵒᵈ // SupIrred a}) ∈
        OrderDual.ofDual I := Iff.rfl

/-- Membership characterization for the inverse of
`lowerSetSupIrredDualOrderIsoUpperSetInfIrred L`. -/
@[simp, grind =] lemma mem_ofDual_lowerSetSupIrredDualOrderIsoUpperSetInfIrred_symm_iff {L : Type*}
    [SemilatticeInf L] (U : UpperSet {a : L // InfIrred a}) (M : {a : Lᵒᵈ // SupIrred a}) :
    M ∈ OrderDual.ofDual ((lowerSetSupIrredDualOrderIsoUpperSetInfIrred L).symm U) ↔
      (⟨OrderDual.ofDual M.val, supIrred_toDual.mp M.property⟩ : {a : L // InfIrred a}) ∈ U :=
        Iff.rfl

/-- **Birkhoff's Order-Filter Representation**: any finite distributive lattice $L$ with greatest
element $\top$ is canonically order-isomorphic to `UpperSet {a : L // InfIrred a}` (ordered by
reverse inclusion), sending $K \mapsto \{M \in \mathcal{M}(L) \mid K \le M\}$ with inverse
$U \mapsto \inf U$. -/
noncomputable def OrderIso.upperSetInfIrredOfFinite (L : Type*) [DistribLattice L] [OrderTop L]
    [Finite L] : L ≃o UpperSet {a : L // InfIrred a} :=
  let _ : Fintype Lᵒᵈ := Fintype.ofFinite Lᵒᵈ
  let _ : DecidablePred (SupIrred (α := Lᵒᵈ)) := Classical.decPred _
  (OrderIso.dualDual L).trans <| (OrderIso.lowerSetSupIrred (α := Lᵒᵈ)).dual.trans
    (lowerSetSupIrredDualOrderIsoUpperSetInfIrred L)

/-- Definitional unfolding of `OrderIso.upperSetInfIrredOfFinite`. -/
lemma OrderIso.upperSetInfIrredOfFinite_def (L : Type*) [DistribLattice L] [OrderTop L]
    [Finite L] : OrderIso.upperSetInfIrredOfFinite L =
      (let _ : Fintype Lᵒᵈ := Fintype.ofFinite Lᵒᵈ
      let _ : DecidablePred (SupIrred (α := Lᵒᵈ)) := Classical.decPred _
      (OrderIso.dualDual L).trans <| (OrderIso.lowerSetSupIrred (α := Lᵒᵈ)).dual.trans
        (lowerSetSupIrredDualOrderIsoUpperSetInfIrred L)) := rfl

/-- A meet-irreducible element $M$ belongs to `OrderIso.upperSetInfIrredOfFinite L K` if and only
if $K \le M$. -/
@[simp, grind =] theorem OrderIso.mem_upperSetInfIrredOfFinite_iff (L : Type*) [DistribLattice L]
    [OrderTop L] [Finite L] (K : L) (M : {a : L // InfIrred a}) :
    M ∈ OrderIso.upperSetInfIrredOfFinite L K ↔ K ≤ M.val := Iff.rfl

/-- Carrier set of `OrderIso.upperSetInfIrredOfFinite L K`. -/
@[simp, grind =] theorem OrderIso.coe_upperSetInfIrredOfFinite_apply (L : Type*) [DistribLattice L]
    [OrderTop L] [Finite L] (K : L) :
    (OrderIso.upperSetInfIrredOfFinite L K : Set {a : L // InfIrred a}) = {M | K ≤ M.val} := rfl

/-- The inverse of `OrderIso.upperSetInfIrredOfFinite` sends an upper set $U$ of meet-irreducible
elements to $\inf U$. -/
@[simp, grind =] theorem OrderIso.upperSetInfIrredOfFinite_symm_apply (L : Type*)
    [DistribLattice L] [OrderTop L] [Finite L] (U : UpperSet {a : L // InfIrred a}) :
    (OrderIso.upperSetInfIrredOfFinite L).symm U =
      (U : Set {a : L // InfIrred a}).toFinite.toFinset.inf Subtype.val := by
  apply (OrderIso.upperSetInfIrredOfFinite L).injective; ext M
  simp only [SetLike.mem_coe, OrderIso.apply_symm_apply, OrderIso.mem_upperSetInfIrredOfFinite_iff,
    M.property.infPrime.finset_inf_le]
  exact ⟨fun hMU ↦ ⟨M, (Set.Finite.mem_toFinset _).mpr hMU, le_rfl⟩,
    fun ⟨P, hPU, hPM⟩ ↦ U.upper hPM ((Set.Finite.mem_toFinset _).mp hPU)⟩

/-- Characterization of `a ≤ (OrderIso.upperSetInfIrredOfFinite L).symm U` via universal lower
bounds on $U$. -/
theorem OrderIso.le_upperSetInfIrredOfFinite_symm_iff (L : Type*) [DistribLattice L] [OrderTop L]
    [Finite L] (a : L) (U : UpperSet {a : L // InfIrred a}) :
    a ≤ (OrderIso.upperSetInfIrredOfFinite L).symm U ↔ ∀ x ∈ U, a ≤ x.val := by
  rw [(OrderIso.upperSetInfIrredOfFinite L).le_symm_apply]
  exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩

/-- `OrderIso.upperSetInfIrredOfFinite` preserves $\top$. -/
theorem OrderIso.upperSetInfIrredOfFinite_top (L : Type*) [DistribLattice L] [OrderTop L]
    [Finite L] : OrderIso.upperSetInfIrredOfFinite L ⊤ = ⊤ :=
  (OrderIso.upperSetInfIrredOfFinite L).map_top

/-- On a finite bounded distributive lattice, `OrderIso.upperSetInfIrredOfFinite` preserves
$\bot$. -/
theorem OrderIso.upperSetInfIrredOfFinite_bot (L : Type*) [DistribLattice L] [BoundedOrder L]
    [Finite L] : OrderIso.upperSetInfIrredOfFinite L ⊥ = ⊥ :=
  (OrderIso.upperSetInfIrredOfFinite L).map_bot

/-- `OrderIso.upperSetInfIrredOfFinite` preserves binary joins. -/
theorem OrderIso.upperSetInfIrredOfFinite_sup (L : Type*) [DistribLattice L] [OrderTop L]
    [Finite L] (a b : L) : OrderIso.upperSetInfIrredOfFinite L (a ⊔ b) =
      OrderIso.upperSetInfIrredOfFinite L a ⊔ OrderIso.upperSetInfIrredOfFinite L b :=
  (OrderIso.upperSetInfIrredOfFinite L).map_sup a b

/-- `OrderIso.upperSetInfIrredOfFinite` preserves binary meets. -/
theorem OrderIso.upperSetInfIrredOfFinite_inf (L : Type*) [DistribLattice L] [OrderTop L]
    [Finite L] (a b : L) : OrderIso.upperSetInfIrredOfFinite L (a ⊓ b) =
      OrderIso.upperSetInfIrredOfFinite L a ⊓ OrderIso.upperSetInfIrredOfFinite L b :=
  (OrderIso.upperSetInfIrredOfFinite L).map_inf a b

/-- Implicit-carrier specialization of `OrderIso.upperSetInfIrredOfFinite` under `[Fintype L]`,
dual to `OrderIso.lowerSetSupIrred` without decidability assumptions. -/
noncomputable def OrderIso.upperSetInfIrred {L : Type*} [DistribLattice L] [Fintype L]
    [OrderTop L] : L ≃o UpperSet {a : L // InfIrred a} := OrderIso.upperSetInfIrredOfFinite L

/-- Definitional unfolding of `OrderIso.upperSetInfIrred`. -/
lemma OrderIso.upperSetInfIrred_def {L : Type*} [DistribLattice L] [Fintype L] [OrderTop L] :
    (OrderIso.upperSetInfIrred : L ≃o UpperSet {a : L // InfIrred a}) =
      OrderIso.upperSetInfIrredOfFinite L := rfl

/-- A meet-irreducible element $M$ belongs to `OrderIso.upperSetInfIrred K` if and only if
$K \le M$. -/
@[simp, grind =] theorem OrderIso.mem_upperSetInfIrred_iff {L : Type*} [DistribLattice L]
    [Fintype L] [OrderTop L] (K : L) (M : {a : L // InfIrred a}) :
    M ∈ OrderIso.upperSetInfIrred K ↔ K ≤ M.val := Iff.rfl

/-- Carrier set of `OrderIso.upperSetInfIrred K`. -/
@[simp, grind =] theorem OrderIso.coe_upperSetInfIrred_apply {L : Type*} [DistribLattice L]
    [Fintype L] [OrderTop L] (K : L) :
    (OrderIso.upperSetInfIrred K : Set {a : L // InfIrred a}) = {M | K ≤ M.val} := rfl

/-- The inverse of `OrderIso.upperSetInfIrred` sends an upper set $U$ of meet-irreducible elements
to $\inf U$. -/
@[simp, grind =] theorem OrderIso.upperSetInfIrred_symm_apply {L : Type*} [DistribLattice L]
    [Fintype L] [OrderTop L] (U : UpperSet {a : L // InfIrred a}) :
    OrderIso.upperSetInfIrred.symm U =
      (U : Set {a : L // InfIrred a}).toFinite.toFinset.inf Subtype.val :=
  OrderIso.upperSetInfIrredOfFinite_symm_apply L U

/-- Compatibility of `OrderIso.upperSetInfIrredOfFinite` with `OrderIso.upperSetInfIrred`. -/
theorem OrderIso.upperSetInfIrredOfFinite_eq_upperSetInfIrred (L : Type*) [DistribLattice L]
    [Fintype L] [OrderTop L] : OrderIso.upperSetInfIrredOfFinite L = OrderIso.upperSetInfIrred :=
  rfl

/-- A join-irreducible element $J$ belongs to `OrderIso.lowerSetSupIrred K` if and only if
$J \le K$. -/
@[simp, grind =] theorem OrderIso.mem_lowerSetSupIrred_iff {L : Type*} [DistribLattice L]
    [Fintype L] [DecidablePred (SupIrred (α := L))] [OrderBot L] (K : L)
    (J : {a : L // SupIrred a}) : J ∈ OrderIso.lowerSetSupIrred K ↔ J.val ≤ K := Iff.rfl

/-- Carrier set of `OrderIso.lowerSetSupIrred K`. -/
@[simp, grind =] theorem OrderIso.coe_lowerSetSupIrred_apply {L : Type*} [DistribLattice L]
    [Fintype L] [DecidablePred (SupIrred (α := L))] [OrderBot L] (K : L) :
    (OrderIso.lowerSetSupIrred K : Set {a : L // SupIrred a}) = {J | J.val ≤ K} := rfl

/-- The inverse of `OrderIso.lowerSetSupIrred` sends a lower set $I$ of join-irreducible elements
to $\sup I$. -/
@[simp, grind =] theorem OrderIso.lowerSetSupIrred_symm_apply {L : Type*} [DistribLattice L]
    [Fintype L] [DecidablePred (SupIrred (α := L))] [OrderBot L]
    (I : LowerSet {a : L // SupIrred a}) : OrderIso.lowerSetSupIrred.symm I =
      (I : Set {a : L // SupIrred a}).toFinite.toFinset.sup Subtype.val := by
  apply OrderIso.lowerSetSupIrred.injective; ext J
  simp only [SetLike.mem_coe, OrderIso.apply_symm_apply, OrderIso.mem_lowerSetSupIrred_iff,
    J.property.supPrime.le_finset_sup]
  exact ⟨fun hJI ↦ ⟨J, (Set.Finite.mem_toFinset _).mpr hJI, le_rfl⟩,
    fun ⟨P, hPI, hJP⟩ ↦ I.lower hJP ((Set.Finite.mem_toFinset _).mp hPI)⟩

/-- **Birkhoff's Order-Ideal Representation**: any finite distributive lattice $L$ with least
element $\bot$ is canonically order-isomorphic to `LowerSet {a : L // SupIrred a}` (ordered by
inclusion), extending `OrderIso.lowerSetSupIrred` without `Fintype` or decidability binders. -/
noncomputable def OrderIso.lowerSetSupIrredOfFinite (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] : L ≃o LowerSet {a : L // SupIrred a} :=
  let _ : Fintype L := Fintype.ofFinite L
  let _ : DecidablePred (SupIrred (α := L)) := Classical.decPred _
  OrderIso.lowerSetSupIrred

/-- Definitional unfolding of `OrderIso.lowerSetSupIrredOfFinite`. -/
lemma OrderIso.lowerSetSupIrredOfFinite_def (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] : OrderIso.lowerSetSupIrredOfFinite L =
      (let _ : Fintype L := Fintype.ofFinite L
      let _ : DecidablePred (SupIrred (α := L)) := Classical.decPred _
      OrderIso.lowerSetSupIrred) := rfl

/-- Carrier set of `OrderIso.lowerSetSupIrredOfFinite L K`. -/
@[simp, grind =] theorem OrderIso.coe_lowerSetSupIrredOfFinite_apply (L : Type*) [DistribLattice L]
    [OrderBot L] [Finite L] (K : L) :
    (OrderIso.lowerSetSupIrredOfFinite L K : Set {a : L // SupIrred a}) = {J | J.val ≤ K} := rfl

/-- A join-irreducible element $J$ belongs to `OrderIso.lowerSetSupIrredOfFinite L K` if and only
if $J \le K$. -/
@[simp, grind =] theorem OrderIso.mem_lowerSetSupIrredOfFinite_iff (L : Type*) [DistribLattice L]
    [OrderBot L] [Finite L] (K : L) (J : {a : L // SupIrred a}) :
    J ∈ OrderIso.lowerSetSupIrredOfFinite L K ↔ J.val ≤ K := Iff.rfl

/-- The inverse of `OrderIso.lowerSetSupIrredOfFinite` sends a lower set $I$ of join-irreducible
elements to $\sup I$. -/
@[simp, grind =] theorem OrderIso.lowerSetSupIrredOfFinite_symm_apply (L : Type*)
    [DistribLattice L] [OrderBot L] [Finite L] (I : LowerSet {a : L // SupIrred a}) :
    (OrderIso.lowerSetSupIrredOfFinite L).symm I =
      (I : Set {a : L // SupIrred a}).toFinite.toFinset.sup Subtype.val := by
  classical let _ : Fintype L := Fintype.ofFinite L; exact OrderIso.lowerSetSupIrred_symm_apply I

/-- Characterization of `(OrderIso.lowerSetSupIrredOfFinite L).symm I ≤ a` via universal upper
bounds on $I$. -/
theorem OrderIso.lowerSetSupIrredOfFinite_symm_le_iff (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] (I : LowerSet {a : L // SupIrred a}) (a : L) :
    (OrderIso.lowerSetSupIrredOfFinite L).symm I ≤ a ↔ ∀ x ∈ I, x.val ≤ a := by
  rw [(OrderIso.lowerSetSupIrredOfFinite L).symm_apply_le]
  exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩

/-- `OrderIso.lowerSetSupIrredOfFinite` preserves $\bot$. -/
theorem OrderIso.lowerSetSupIrredOfFinite_bot (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] : OrderIso.lowerSetSupIrredOfFinite L ⊥ = ⊥ :=
  (OrderIso.lowerSetSupIrredOfFinite L).map_bot

/-- On a finite bounded distributive lattice, `OrderIso.lowerSetSupIrredOfFinite` preserves
$\top$. -/
theorem OrderIso.lowerSetSupIrredOfFinite_top (L : Type*) [DistribLattice L] [BoundedOrder L]
    [Finite L] : OrderIso.lowerSetSupIrredOfFinite L ⊤ = ⊤ :=
  (OrderIso.lowerSetSupIrredOfFinite L).map_top

/-- `OrderIso.lowerSetSupIrredOfFinite` preserves binary joins. -/
theorem OrderIso.lowerSetSupIrredOfFinite_sup (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] (a b : L) : OrderIso.lowerSetSupIrredOfFinite L (a ⊔ b) =
      OrderIso.lowerSetSupIrredOfFinite L a ⊔ OrderIso.lowerSetSupIrredOfFinite L b :=
  (OrderIso.lowerSetSupIrredOfFinite L).map_sup a b

/-- `OrderIso.lowerSetSupIrredOfFinite` preserves binary meets. -/
theorem OrderIso.lowerSetSupIrredOfFinite_inf (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] (a b : L) : OrderIso.lowerSetSupIrredOfFinite L (a ⊓ b) =
      OrderIso.lowerSetSupIrredOfFinite L a ⊓ OrderIso.lowerSetSupIrredOfFinite L b :=
  (OrderIso.lowerSetSupIrredOfFinite L).map_inf a b

/-- Compatibility of `OrderIso.lowerSetSupIrredOfFinite` with `OrderIso.lowerSetSupIrred`. -/
theorem OrderIso.lowerSetSupIrredOfFinite_eq_lowerSetSupIrred (L : Type*) [DistribLattice L]
    [OrderBot L] [Fintype L] [DecidablePred (SupIrred (α := L))] :
    OrderIso.lowerSetSupIrredOfFinite L = OrderIso.lowerSetSupIrred := by ext a x; rfl

end BirkhoffAntichainRepresentation

section BirkhoffAntichainBijections

private noncomputable def upperSetEquivAntichain (α : Type*) [PartialOrder α] [Finite α] :
    UpperSet α ≃ {A : Finset α // IsAntichain (· ≤ ·) (A : Set α)} where
  toFun U := ⟨{x : α | Minimal (· ∈ U) x}.toFinite.toFinset, by
    rw [Set.Finite.coe_toFinset]; exact setOfPred_minimal_antichain _⟩
  invFun A := upperClosure (A.val : Set α)
  left_inv U := by
    ext x; rw [SetLike.mem_coe, mem_upperClosure, Set.Finite.coe_toFinset]
    refine ⟨fun ⟨b, hb, hbx⟩ ↦ U.upper hbx hb.prop, fun hx ↦ ?_⟩
    obtain ⟨b, hbx, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) x hx; exact ⟨b, hb, hbx⟩
  right_inv A := by
    ext x; simp only [Set.Finite.mem_toFinset]; exact A.property.minimal_mem_upperClosure_iff_mem

private noncomputable def lowerSetEquivAntichain (α : Type*) [PartialOrder α] [Finite α] :
    LowerSet α ≃ {B : Finset α // IsAntichain (· ≤ ·) (B : Set α)} where
  toFun I := ⟨{x : α | Maximal (· ∈ I) x}.toFinite.toFinset, by
    rw [Set.Finite.coe_toFinset]; exact setOfPred_maximal_antichain _⟩
  invFun B := lowerClosure (B.val : Set α)
  left_inv I := by
    ext x; rw [SetLike.mem_coe, mem_lowerClosure, Set.Finite.coe_toFinset]
    refine ⟨fun ⟨b, hb, hxb⟩ ↦ I.lower hxb hb.prop, fun hx ↦ ?_⟩
    obtain ⟨b, hxb, hb⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ I) x hx; exact ⟨b, hb, hxb⟩
  right_inv B := by
    ext x; simp only [Set.Finite.mem_toFinset]; exact B.property.maximal_mem_lowerClosure_iff_mem

private lemma upperSetInfIrredOfFinite_symm_upperClosure {L : Type*} [DistribLattice L]
    [OrderTop L] [Finite L] (A : {A : Finset {a : L // InfIrred a} //
      IsAntichain (· ≤ ·) (A : Set {a : L // InfIrred a})}) :
    (OrderIso.upperSetInfIrredOfFinite L).symm (upperClosure (A.val : Set {a : L // InfIrred a})) =
      A.val.inf Subtype.val := by
  apply (OrderIso.upperSetInfIrredOfFinite L).injective; ext M
  rw [OrderIso.apply_symm_apply, SetLike.mem_coe, mem_upperClosure, SetLike.mem_coe,
    OrderIso.mem_upperSetInfIrredOfFinite_iff, M.property.infPrime.finset_inf_le]
  simp only [Finset.mem_coe]; exact Iff.rfl

private lemma lowerSetSupIrredOfFinite_symm_lowerClosure {L : Type*} [DistribLattice L]
    [OrderBot L] [Finite L] (B : {B : Finset {a : L // SupIrred a} //
      IsAntichain (· ≤ ·) (B : Set {a : L // SupIrred a})}) :
    (OrderIso.lowerSetSupIrredOfFinite L).symm (lowerClosure (B.val : Set {a : L // SupIrred a})) =
      B.val.sup Subtype.val := by
  apply (OrderIso.lowerSetSupIrredOfFinite L).injective; ext J
  rw [OrderIso.apply_symm_apply, SetLike.mem_coe, mem_lowerClosure, SetLike.mem_coe,
    OrderIso.mem_lowerSetSupIrredOfFinite_iff, J.property.supPrime.le_finset_sup]
  simp only [Finset.mem_coe]; exact Iff.rfl

/-- Canonical bijection between a finite distributive lattice $L$ with greatest element $\top$ and
the antichains of `{a : L // InfIrred a}`, sending $K \in L$ to the minimal meet-irreducible
elements above $K$ and an antichain $A$ to $\inf A$. -/
noncomputable def meetIrreducibleAntichainEquiv (L : Type*) [DistribLattice L] [OrderTop L]
    [Finite L] : L ≃ {A : Finset {a : L // InfIrred a} //
      IsAntichain (· ≤ ·) (A : Set {a : L // InfIrred a})} where
  toFun K := ⟨{x : {a : L // InfIrred a} |
      Minimal (· ∈ OrderIso.upperSetInfIrredOfFinite L K) x}.toFinite.toFinset,
    by rw [Set.Finite.coe_toFinset]; exact setOfPred_minimal_antichain _⟩
  invFun A := A.val.inf Subtype.val
  left_inv K := by
    let e := (OrderIso.upperSetInfIrredOfFinite L).toEquiv.trans
      (upperSetEquivAntichain {a : L // InfIrred a})
    exact (upperSetInfIrredOfFinite_symm_upperClosure (e K)).symm.trans (e.left_inv K)
  right_inv A := by
    let e := (OrderIso.upperSetInfIrredOfFinite L).toEquiv.trans
      (upperSetEquivAntichain {a : L // InfIrred a})
    have h := e.right_inv A
    change e ((OrderIso.upperSetInfIrredOfFinite L).symm (upperClosure (A.val : Set _))) = A at h
    rwa [upperSetInfIrredOfFinite_symm_upperClosure] at h

/-- Definitional unfolding of `meetIrreducibleAntichainEquiv`. -/
lemma meetIrreducibleAntichainEquiv_def (L : Type*) [DistribLattice L] [OrderTop L] [Finite L] :
    meetIrreducibleAntichainEquiv L =
      ⟨fun K ↦ ⟨{x : {a : L // InfIrred a} |
          Minimal (· ∈ OrderIso.upperSetInfIrredOfFinite L K) x}.toFinite.toFinset,
        by rw [Set.Finite.coe_toFinset]; exact setOfPred_minimal_antichain _⟩,
      fun A ↦ A.val.inf Subtype.val, (meetIrreducibleAntichainEquiv L).left_inv,
      (meetIrreducibleAntichainEquiv L).right_inv⟩ := rfl

/-- Forward value of `meetIrreducibleAntichainEquiv` at $K \in L$ in a finite distributive lattice
$L$ with greatest element $\top$. -/
@[simp, grind =] theorem coe_meetIrreducibleAntichainEquiv_apply {L : Type*} [DistribLattice L]
    [OrderTop L] [Finite L] (K : L) :
    (meetIrreducibleAntichainEquiv L K : Finset {a : L // InfIrred a}) =
      {x : {a : L // InfIrred a} |
        Minimal (· ∈ OrderIso.upperSetInfIrredOfFinite L K) x}.toFinite.toFinset := rfl

/-- Carrier set of `meetIrreducibleAntichainEquiv` at $K \in L$ in a finite distributive lattice
$L$ with greatest element $\top$. -/
@[grind =] theorem coe_set_meetIrreducibleAntichainEquiv_apply {L : Type*} [DistribLattice L]
    [OrderTop L] [Finite L] (K : L) :
    ((meetIrreducibleAntichainEquiv L K : Finset {a : L // InfIrred a}) :
      Set {a : L // InfIrred a}) =
      {x : {a : L // InfIrred a} | Minimal (· ∈ OrderIso.upperSetInfIrredOfFinite L K) x} :=
  Set.Finite.coe_toFinset _

/-- Inverse of `meetIrreducibleAntichainEquiv`, sending an antichain $A$ of meet-irreducible
elements to $\inf A$. -/
@[simp, grind =] theorem meetIrreducibleAntichainEquiv_symm_apply {L : Type*} [DistribLattice L]
    [OrderTop L] [Finite L] (A : {A : Finset {a : L // InfIrred a} //
      IsAntichain (· ≤ ·) (A : Set {a : L // InfIrred a})}) :
    (meetIrreducibleAntichainEquiv L).symm A = A.val.inf Subtype.val := rfl

/-- **Birkhoff Meet-Antichain Uniqueness**: every element $K$ of a finite distributive lattice $L$
with greatest element $\top$ is the infimum of a unique antichain of meet-irreducible elements. -/
theorem existsUnique_antichain_infIrred_inf_eq {L : Type*} [DistribLattice L] [OrderTop L]
    [Finite L] (K : L) :
    ∃! A : Finset L,
      (∀ M ∈ A, InfIrred M) ∧ IsAntichain (· ≤ ·) (A : Set L) ∧ A.inf id = K := by
  classical
  let emb : {a : L // InfIrred a} ↪ L := ⟨Subtype.val, Subtype.val_injective⟩
  let A₀ := meetIrreducibleAntichainEquiv L K
  refine ⟨A₀.val.map emb, ⟨?_, ?_, ?_⟩, fun A ⟨hA_irr, hA_anti, hA_inf⟩ ↦ ?_⟩
  · intro M hM; rcases Finset.mem_map.mp hM with ⟨m, _, rfl⟩; exact m.property
  · intro x hx y hy hne hxy
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨mx, hmx, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨my, hmy, rfl⟩
    exact A₀.property hmx hmy (fun h ↦ hne (congrArg Subtype.val h)) hxy
  · rw [Finset.inf_map]
    exact (meetIrreducibleAntichainEquiv_symm_apply A₀).symm.trans
      ((meetIrreducibleAntichainEquiv L).symm_apply_apply K)
  · let A' : Finset {a : L // InfIrred a} := A.subtype InfIrred
    have hA'_anti : IsAntichain (· ≤ ·) (A' : Set {a : L // InfIrred a}) := fun x hx y hy hne ↦
      hA_anti (Finset.mem_subtype.mp (Finset.mem_coe.mp hx))
        (Finset.mem_subtype.mp (Finset.mem_coe.mp hy)) (fun h ↦ hne (Subtype.ext h))
    have hA'_inf : A'.inf Subtype.val = K := by
      rw [← hA_inf]
      exact le_antisymm
        (Finset.le_inf fun x hx ↦
          Finset.inf_le (f := Subtype.val) (b := ⟨x, hA_irr x hx⟩) (Finset.mem_subtype.mpr hx))
        (Finset.le_inf fun x hx ↦ Finset.inf_le (f := id) (Finset.mem_subtype.mp hx))
    have hA'_eq : (⟨A', hA'_anti⟩ :
        {B : Finset {a : L // InfIrred a} // IsAntichain (· ≤ ·) (B : Set {a : L // InfIrred a})}) =
        A₀ := (meetIrreducibleAntichainEquiv L).symm.injective
      (by rw [meetIrreducibleAntichainEquiv_symm_apply, hA'_inf, Equiv.symm_apply_apply])
    have hmap : A'.map emb = A := by
      ext x
      simp only [A', emb, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
        Subtype.exists]
      exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hA_irr x hx, hx, rfl⟩⟩
    exact hmap.symm.trans (congrArg (fun C ↦ C.val.map emb) hA'_eq)

/-- Canonical bijection between a finite distributive lattice $L$ with least element $\bot$ and
the antichains of `{a : L // SupIrred a}`, sending $K \in L$ to the maximal join-irreducible
elements below $K$ and an antichain $B$ to $\sup B$. -/
noncomputable def joinIrreducibleAntichainEquiv (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] : L ≃ {B : Finset {a : L // SupIrred a} //
      IsAntichain (· ≤ ·) (B : Set {a : L // SupIrred a})} where
  toFun K := ⟨{x : {a : L // SupIrred a} |
      Maximal (· ∈ OrderIso.lowerSetSupIrredOfFinite L K) x}.toFinite.toFinset,
    by rw [Set.Finite.coe_toFinset]; exact setOfPred_maximal_antichain _⟩
  invFun B := B.val.sup Subtype.val
  left_inv K := by
    let e := (OrderIso.lowerSetSupIrredOfFinite L).toEquiv.trans
      (lowerSetEquivAntichain {a : L // SupIrred a})
    exact (lowerSetSupIrredOfFinite_symm_lowerClosure (e K)).symm.trans (e.left_inv K)
  right_inv B := by
    let e := (OrderIso.lowerSetSupIrredOfFinite L).toEquiv.trans
      (lowerSetEquivAntichain {a : L // SupIrred a})
    have h := e.right_inv B
    change e ((OrderIso.lowerSetSupIrredOfFinite L).symm (lowerClosure (B.val : Set _))) = B at h
    rwa [lowerSetSupIrredOfFinite_symm_lowerClosure] at h

/-- Definitional unfolding of `joinIrreducibleAntichainEquiv`. -/
lemma joinIrreducibleAntichainEquiv_def (L : Type*) [DistribLattice L] [OrderBot L] [Finite L] :
    joinIrreducibleAntichainEquiv L =
      ⟨fun K ↦ ⟨{x : {a : L // SupIrred a} |
          Maximal (· ∈ OrderIso.lowerSetSupIrredOfFinite L K) x}.toFinite.toFinset,
        by rw [Set.Finite.coe_toFinset]; exact setOfPred_maximal_antichain _⟩,
      fun B ↦ B.val.sup Subtype.val, (joinIrreducibleAntichainEquiv L).left_inv,
      (joinIrreducibleAntichainEquiv L).right_inv⟩ := rfl

/-- Forward value of `joinIrreducibleAntichainEquiv` at $K \in L$ in a finite distributive lattice
$L$ with least element $\bot$. -/
@[simp, grind =] theorem coe_joinIrreducibleAntichainEquiv_apply {L : Type*} [DistribLattice L]
    [OrderBot L] [Finite L] (K : L) :
    (joinIrreducibleAntichainEquiv L K : Finset {a : L // SupIrred a}) =
      {x : {a : L // SupIrred a} |
        Maximal (· ∈ OrderIso.lowerSetSupIrredOfFinite L K) x}.toFinite.toFinset := rfl

/-- Carrier set of `joinIrreducibleAntichainEquiv` at $K \in L$ in a finite distributive lattice
$L$ with least element $\bot$. -/
@[grind =] theorem coe_set_joinIrreducibleAntichainEquiv_apply {L : Type*} [DistribLattice L]
    [OrderBot L] [Finite L] (K : L) :
    ((joinIrreducibleAntichainEquiv L K : Finset {a : L // SupIrred a}) :
      Set {a : L // SupIrred a}) =
      {x : {a : L // SupIrred a} | Maximal (· ∈ OrderIso.lowerSetSupIrredOfFinite L K) x} :=
  Set.Finite.coe_toFinset _

/-- Inverse of `joinIrreducibleAntichainEquiv`, sending an antichain $B$ of join-irreducible
elements to $\sup B$. -/
@[simp, grind =] theorem joinIrreducibleAntichainEquiv_symm_apply {L : Type*} [DistribLattice L]
    [OrderBot L] [Finite L] (B : {B : Finset {a : L // SupIrred a} //
      IsAntichain (· ≤ ·) (B : Set {a : L // SupIrred a})}) :
    (joinIrreducibleAntichainEquiv L).symm B = B.val.sup Subtype.val := rfl

/-- **Birkhoff Join-Antichain Uniqueness**: every element $K$ of a finite distributive lattice $L$
with least element $\bot$ is the supremum of a unique antichain of join-irreducible elements. -/
theorem existsUnique_antichain_supIrred_sup_eq {L : Type*} [DistribLattice L] [OrderBot L]
    [Finite L] (K : L) :
    ∃! B : Finset L,
      (∀ J ∈ B, SupIrred J) ∧ IsAntichain (· ≤ ·) (B : Set L) ∧ B.sup id = K := by
  classical
  let emb : {a : L // SupIrred a} ↪ L := ⟨Subtype.val, Subtype.val_injective⟩
  let B₀ := joinIrreducibleAntichainEquiv L K
  refine ⟨B₀.val.map emb, ⟨?_, ?_, ?_⟩, fun B ⟨hB_irr, hB_anti, hB_sup⟩ ↦ ?_⟩
  · intro J hJ; rcases Finset.mem_map.mp hJ with ⟨j, _, rfl⟩; exact j.property
  · intro x hx y hy hne hxy
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨jx, hjx, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨jy, hjy, rfl⟩
    exact B₀.property hjx hjy (fun h ↦ hne (congrArg Subtype.val h)) hxy
  · rw [Finset.sup_map]
    exact (joinIrreducibleAntichainEquiv_symm_apply B₀).symm.trans
      ((joinIrreducibleAntichainEquiv L).symm_apply_apply K)
  · let B' : Finset {a : L // SupIrred a} := B.subtype SupIrred
    have hB'_anti : IsAntichain (· ≤ ·) (B' : Set {a : L // SupIrred a}) := fun x hx y hy hne ↦
      hB_anti (Finset.mem_subtype.mp (Finset.mem_coe.mp hx))
        (Finset.mem_subtype.mp (Finset.mem_coe.mp hy)) (fun h ↦ hne (Subtype.ext h))
    have hB'_sup : B'.sup Subtype.val = K := by
      rw [← hB_sup]
      exact le_antisymm
        (Finset.sup_le fun x hx ↦ Finset.le_sup (f := id) (Finset.mem_subtype.mp hx))
        (Finset.sup_le fun x hx ↦
          Finset.le_sup (f := Subtype.val) (b := ⟨x, hB_irr x hx⟩) (Finset.mem_subtype.mpr hx))
    have hB'_eq : (⟨B', hB'_anti⟩ :
        {C : Finset {a : L // SupIrred a} // IsAntichain (· ≤ ·) (C : Set {a : L // SupIrred a})}) =
        B₀ := (joinIrreducibleAntichainEquiv L).symm.injective
      (by rw [joinIrreducibleAntichainEquiv_symm_apply, hB'_sup, Equiv.symm_apply_apply])
    have hmap : B'.map emb = B := by
      ext x
      simp only [B', emb, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
        Subtype.exists]
      exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hB_irr x hx, hx, rfl⟩⟩
    exact hmap.symm.trans (congrArg (fun C ↦ C.val.map emb) hB'_eq)

end BirkhoffAntichainBijections

section NonVacuityWitnesses

private lemma isAtom_fin2_fst : IsAtom ((1 : Fin 2), (0 : Fin 2)) :=
  ⟨by decide, by
    rintro ⟨⟨_ | _ | _, _⟩, ⟨_ | _ | _, _⟩⟩ hx <;>
      first | rfl | exact absurd rfl hx.ne | nomatch hx.le.2⟩

private lemma isCoatom_fin2_fst : IsCoatom ((1 : Fin 2), (0 : Fin 2)) :=
  ⟨by decide, by
    rintro ⟨⟨_ | _ | _, _⟩, ⟨_ | _ | _, _⟩⟩ hx <;>
      first | rfl | exact absurd rfl hx.ne | nomatch hx.le.1⟩

private lemma isCoatom_fin2_snd : IsCoatom ((0 : Fin 2), (1 : Fin 2)) :=
  ⟨by decide, by
    rintro ⟨⟨_ | _ | _, _⟩, ⟨_ | _ | _, _⟩⟩ hx <;>
      first | rfl | exact absurd rfl hx.ne | nomatch hx.le.2⟩

/-- Nontrivial positive and negative witnesses on `Fin 2 × Fin 2` for `InfIrred`, `SupIrred`, and
unique antichain meet decomposition. -/
theorem exists_nontrivial_antichain_infIrred_fin2_prod :
    ∃ (a b c : Fin 2 × Fin 2),
      IsAtom a ∧ SupIrred a ∧ ¬ SupIrred c ∧
        IsCoatom a ∧ IsCoatom b ∧ InfIrred a ∧ InfIrred b ∧ ¬ InfIrred c ∧
        a ≠ b ∧ ({a, b} : Finset (Fin 2 × Fin 2)).inf id = c ∧
        IsAntichain (· ≤ ·) (({a, b} : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)) := by
  refine ⟨(1, 0), (0, 1), (0, 0), isAtom_fin2_fst, isAtom_fin2_fst.supIrred, not_supIrred_bot,
    isCoatom_fin2_fst, isCoatom_fin2_snd, isCoatom_fin2_fst.infIrred, isCoatom_fin2_snd.infIrred,
    ?_, by decide, by decide, ?_⟩
  · rw [infIrred_iff_ne_top_and_forall]
    rintro ⟨_, h⟩
    rcases h (1, 0) (0, 1) (by decide) with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  · intro x hx y hy hne hle
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hne rfl
    · exact absurd hle.1 (by decide)
    · exact absurd hle.2 (by decide)
    · exact hne rfl

end NonVacuityWitnesses
