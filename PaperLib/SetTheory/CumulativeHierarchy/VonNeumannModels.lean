module

public import PaperLib.SetTheory.CumulativeHierarchy.GrothendieckUniverse
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection

/-!
# Models of $\mathrm{Z}$, $\mathrm{ZC}$, and $\mathrm{ZFC}$ in the Von Neumann Hierarchy

This module classifies which axioms of Zermelo–Fraenkel set theory with Choice ($\mathrm{ZFC}$)
hold in stages $V_\alpha$ of the von Neumann cumulative hierarchy on `ZFSet.{u}`, using the
first-order relational language `FirstOrder.Language.setTheory` ($\mathcal{L}_\in$) and its
induced substructures `M.toSubstructure` from `Reflection.lean`, together with the Grothendieck
universe characterization from `GrothendieckUniverse.lean`.

Following Schindler (*Set Theory: Exploring Independence and Truth*, Chapter 2, Exercise 2.6) and
Kunen (*Set Theory: An Introduction to Independence Proofs*, Chapter IV, §3), we establish:

1. **First-order $\mathrm{ZFC}$, $\mathrm{Z}$, and $\mathrm{ZC}$ satisfaction on sets
   `M : ZFSet.{u}`**: we introduce `ZFSet.ZFCAxiom` (all nine axioms: Extensionality, Foundation,
   Pairing, Union, Powerset, Infinity, Separation, Replacement, Choice) and
   `ZFSet.SatisfiesZFCAxiom`, where Separation and Replacement are formulated as genuine first-order
   schemas over `FirstOrder.Language.setTheory.Formula` realized on `M.toSubstructure`. We define
   `ZFSet.SatisfiesZ`, `ZFSet.SatisfiesZC`, and `ZFSet.SatisfiesZFC`.
2. **Limit stages $V_\alpha$ ($\alpha > \omega$) as models of $\mathrm{Z}$ and $\mathrm{ZC}$**:
   every limit ordinal $\alpha > \omega$ yields a transitive model $V_\alpha$ of Zermelo set theory
   with Choice (`ZFSet.satisfiesZ_vonNeumann_of_omega0_lt_isSuccLimit`,
   `ZFSet.satisfiesZC_vonNeumann_of_omega0_lt_isSuccLimit`), i.e., every $\mathrm{ZFC}$ axiom
   except possibly Replacement.
3. **Complete classification of $V_\omega$ (hereditarily finite sets)**: $V_\omega$ satisfies a
   $\mathrm{ZFC}$ axiom if and only if it is not Infinity
   (`ZFSet.satisfiesZFCAxiom_vonNeumann_omega0_iff`).
4. **Failure of first-order Replacement in $V_{\omega + \omega}$**: using an explicit parameter-rich
   first-order $\mathcal{L}_\in$-formula defining the cofinal map $n \mapsto \omega + n$ on
   $\omega$ via finite matchings between $n$ and $(\omega + n) \setminus \omega$, we prove that
   $V_{\omega + \omega}$ satisfies a $\mathrm{ZFC}$ axiom if and only if it is not Replacement
   (`ZFSet.satisfiesZFCAxiom_vonNeumann_omega0_add_omega0_iff`), giving a canonical model of
   $\mathrm{ZC}$ that is not a model of $\mathrm{ZFC}$.
5. **Full $\mathrm{ZFC}$ in inaccessible stages and universe lifts**: every uncountable Grothendieck
   universe — in particular $V_\kappa$ for any strongly inaccessible cardinal $\kappa$
   (`ZFSet.satisfiesZFC_vonNeumann_ord_of_isInaccessible`) and unconditionally
   $V_{\mathrm{Ord}_u}$ in `ZFSet.{u + 1}` (`ZFSet.satisfiesZFC_vonNeumann_univ`) — satisfies all
   nine $\mathrm{ZFC}$ axioms.
6. **Sharpness at successor stages**: for every ordinal $\alpha$, the successor stage
   $V_{\alpha + 1}$ fails Powerset (`ZFSet.not_satisfiesZFCAxiom_vonNeumann_succ_powerset`), and
   $V_1$ already fails Pairing.

## Main declarations

- `ZFSet.ZFCAxiom`, `ZFSet.RelKuratowskiPair`, `ZFSet.SatisfiesZFCAxiom`,
  `ZFSet.SatisfiesZ`, `ZFSet.SatisfiesZC`, `ZFSet.SatisfiesZFC`
- `ZFSet.satisfiesZFCAxiom_vonNeumann_of_omega0_lt_isSuccLimit`,
  `ZFSet.satisfiesZ_vonNeumann_of_omega0_lt_isSuccLimit`,
  `ZFSet.satisfiesZC_vonNeumann_of_omega0_lt_isSuccLimit`
- `ZFSet.satisfiesZFCAxiom_vonNeumann_omega0_iff`, `ZFSet.not_satisfiesZ_vonNeumann_omega0`
- `ZFSet.not_satisfiesZFCAxiom_vonNeumann_omega0_add_omega0_replacement`,
  `ZFSet.satisfiesZFCAxiom_vonNeumann_omega0_add_omega0_iff`,
  `ZFSet.satisfiesZC_and_not_satisfiesZFC_vonNeumann_omega0_add_omega0`
- `ZFSet.satisfiesZFCAxiom_replacement_of_isGrothendieckUniverse`,
  `ZFSet.satisfiesZFC_of_isGrothendieckUniverse_of_omega_mem`,
  `ZFSet.satisfiesZFC_vonNeumann_ord_of_isInaccessible`,
  `ZFSet.satisfiesZFC_vonNeumann_univ`
- `ZFSet.not_satisfiesZFCAxiom_vonNeumann_succ_powerset`,
  `ZFSet.not_satisfiesZFCAxiom_vonNeumann_one_pairing`,
  `ZFSet.exists_satisfiesZFC_and_exists_not`
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace ZFSet

/-! ### Axioms of $\mathrm{ZFC}$, $\mathrm{Z}$, and $\mathrm{ZC}$ on sets -/

/-- The nine axioms (and axiom schemas) of Zermelo–Fraenkel set theory with Choice
($\mathrm{ZFC}$). -/
inductive ZFCAxiom : Type
  /-- The Axiom of Extensionality. -/
  | extensionality
  /-- The Axiom of Foundation (Regularity). -/
  | foundation
  /-- The Axiom of Pairing. -/
  | pairing
  /-- The Axiom of Union. -/
  | union
  /-- The Axiom of Powerset. -/
  | powerset
  /-- The Axiom of Infinity. -/
  | infinity
  /-- The first-order Axiom Schema of Separation (Comprehension). -/
  | separation
  /-- The first-order Axiom Schema of Replacement. -/
  | replacement
  /-- The Axiom of Choice. -/
  | choice
  deriving DecidableEq

/-- Relativized Kuratowski ordered pair `{{a}, {a, b}}` inside `M : ZFSet.{u}`. -/
def RelKuratowskiPair (M p a b : ZFSet.{u}) : Prop :=
  ∃ s ∈ M, ∃ t ∈ M,
    (∀ z ∈ M, z ∈ s ↔ z = a) ∧
    (∀ z ∈ M, z ∈ t ↔ z = a ∨ z = b) ∧
    (∀ z ∈ M, z ∈ p ↔ z = s ∨ z = t)

/-- Unfolding equation for `ZFSet.RelKuratowskiPair`. -/
theorem relKuratowskiPair_def (M p a b : ZFSet.{u}) :
    RelKuratowskiPair M p a b =
      ∃ s ∈ M, ∃ t ∈ M,
        (∀ z ∈ M, z ∈ s ↔ z = a) ∧
        (∀ z ∈ M, z ∈ t ↔ z = a ∨ z = b) ∧
        (∀ z ∈ M, z ∈ p ↔ z = s ∨ z = t) := rfl

/-- On any transitive set `M` closed under unordered pairs, `RelKuratowskiPair M p a b` coincides
with `p = ZFSet.pair a b`. -/
theorem relKuratowskiPair_iff_eq_pair {M p a b : ZFSet.{u}} (hM : M.IsTransitive)
    (hpair : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x, y} : ZFSet.{u}) ∈ M)
    (hp : p ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    RelKuratowskiPair M p a b ↔ p = ZFSet.pair a b := by
  constructor
  · rintro ⟨s, hsM, t, htM, hs, ht, hpm⟩
    have hs_eq : s = ({a} : ZFSet.{u}) := ZFSet.ext fun z ↦ by
      rw [mem_singleton]
      exact ⟨fun hzs ↦ (hs z (hM.mem_trans hzs hsM)).mp hzs,
        fun hza ↦ (hs z (hza ▸ ha)).mpr hza⟩
    have ht_eq : t = ({a, b} : ZFSet.{u}) := ZFSet.ext fun z ↦ by
      rw [mem_pair]
      exact ⟨fun hzt ↦ (ht z (hM.mem_trans hzt htM)).mp hzt,
        fun hzab ↦ (ht z (hzab.elim (· ▸ ha) (· ▸ hb))).mpr hzab⟩
    exact ZFSet.ext fun z ↦ by
      rw [ZFSet.pair, mem_pair, ← hs_eq, ← ht_eq]
      exact ⟨fun hzp ↦ (hpm z (hM.mem_trans hzp hp)).mp hzp,
        fun hzst ↦ (hpm z (hzst.elim (· ▸ hsM) (· ▸ htM))).mpr hzst⟩
  · rintro rfl
    refine ⟨{a}, pair_eq_singleton a ▸ hpair ha ha, {a, b}, hpair ha hb,
      fun _ _ ↦ mem_singleton, fun _ _ ↦ mem_pair, fun _ _ ↦ ?_⟩
    rw [ZFSet.pair, mem_pair]

/-- Satisfaction of an individual $\mathrm{ZFC}$ axiom (or first-order $\mathcal{L}_\in$ schema)
in `(M, ∈)` for a set `M : ZFSet.{u}`. -/
def SatisfiesZFCAxiom (M : ZFSet.{u}) : ZFCAxiom → Prop
  | .extensionality =>
      ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y
  | .foundation =>
      ∀ x ∈ M, (∃ y ∈ M, y ∈ x) → ∃ y ∈ M, y ∈ x ∧ ∀ z ∈ M, z ∈ y → z ∉ x
  | .pairing =>
      ∀ x ∈ M, ∀ y ∈ M, ∃ p ∈ M, ∀ z ∈ M, z ∈ p ↔ z = x ∨ z = y
  | .union =>
      ∀ x ∈ M, ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ ∃ y ∈ M, y ∈ x ∧ z ∈ y
  | .powerset =>
      ∀ x ∈ M, ∃ p ∈ M, ∀ z ∈ M, z ∈ p ↔ ∀ w ∈ M, w ∈ z → w ∈ x
  | .infinity =>
      ∃ I ∈ M,
        (∃ e ∈ M, e ∈ I ∧ ∀ z ∈ M, z ∉ e) ∧
        ∀ x ∈ M, x ∈ I → ∃ s ∈ M, s ∈ I ∧ ∀ z ∈ M, z ∈ s ↔ z ∈ x ∨ z = x
  | .separation =>
      ∀ (n : ℕ) (φ : Language.setTheory.Formula (Fin (n + 1))) (a : M.toSubstructure)
        (p : Fin n → M.toSubstructure),
        ∃ b : M.toSubstructure, ∀ z : M.toSubstructure,
          z.val ∈ b.val ↔ z.val ∈ a.val ∧ φ.Realize (Fin.cons z p)
  | .replacement =>
      ∀ (n : ℕ) (φ : Language.setTheory.Formula (Fin (n + 2))) (a : M.toSubstructure)
        (p : Fin n → M.toSubstructure),
        (∀ x : M.toSubstructure, x.val ∈ a.val →
          ∀ y₁ y₂ : M.toSubstructure,
            φ.Realize (Fin.cons x (Fin.cons y₁ p)) →
            φ.Realize (Fin.cons x (Fin.cons y₂ p)) → y₁ = y₂) →
        ∃ b : M.toSubstructure, ∀ y : M.toSubstructure,
          y.val ∈ b.val ↔ ∃ x : M.toSubstructure, x.val ∈ a.val ∧
            φ.Realize (Fin.cons x (Fin.cons y p))
  | .choice =>
      ∀ x ∈ M, (∀ y ∈ M, y ∈ x → ∃ z ∈ M, z ∈ y) →
        ∃ f ∈ M,
          (∀ p ∈ M, p ∈ f → ∃ y ∈ M, y ∈ x ∧ ∃ z ∈ M, z ∈ y ∧ RelKuratowskiPair M p y z) ∧
          (∀ y ∈ M, y ∈ x → ∃ z ∈ M, z ∈ y ∧ ∃ p ∈ M, p ∈ f ∧ RelKuratowskiPair M p y z) ∧
          (∀ y ∈ M, ∀ z₁ ∈ M, ∀ z₂ ∈ M, ∀ p₁ ∈ M, ∀ p₂ ∈ M,
            p₁ ∈ f → p₂ ∈ f →
            RelKuratowskiPair M p₁ y z₁ → RelKuratowskiPair M p₂ y z₂ → z₁ = z₂)

/-- `M : ZFSet.{u}` satisfies Zermelo set theory $\mathrm{Z}$ (all $\mathrm{ZFC}$ axioms except
Replacement and Choice). -/
def SatisfiesZ (M : ZFSet.{u}) : Prop :=
  ∀ ax : ZFCAxiom, ax ≠ .replacement → ax ≠ .choice → SatisfiesZFCAxiom M ax

/-- Unfolding equation for `ZFSet.SatisfiesZ`. -/
theorem satisfiesZ_def (M : ZFSet.{u}) :
    SatisfiesZ M = ∀ ax : ZFCAxiom, ax ≠ .replacement → ax ≠ .choice → SatisfiesZFCAxiom M ax :=
  rfl

/-- Characterization of `ZFSet.SatisfiesZ` by satisfaction of all $\mathrm{ZFC}$ axioms except
Replacement and Choice. -/
@[simp, grind =]
theorem satisfiesZ_iff {M : ZFSet.{u}} :
    SatisfiesZ M ↔ ∀ ax : ZFCAxiom, ax ≠ .replacement → ax ≠ .choice → SatisfiesZFCAxiom M ax :=
  Iff.rfl

/-- `M : ZFSet.{u}` satisfies Zermelo set theory with Choice $\mathrm{ZC}$ (all $\mathrm{ZFC}$
axioms except Replacement). -/
def SatisfiesZC (M : ZFSet.{u}) : Prop :=
  ∀ ax : ZFCAxiom, ax ≠ .replacement → SatisfiesZFCAxiom M ax

/-- Unfolding equation for `ZFSet.SatisfiesZC`. -/
theorem satisfiesZC_def (M : ZFSet.{u}) :
    SatisfiesZC M = ∀ ax : ZFCAxiom, ax ≠ .replacement → SatisfiesZFCAxiom M ax := rfl

/-- Characterization of `ZFSet.SatisfiesZC` by satisfaction of all $\mathrm{ZFC}$ axioms except
Replacement. -/
@[simp, grind =]
theorem satisfiesZC_iff {M : ZFSet.{u}} :
    SatisfiesZC M ↔ ∀ ax : ZFCAxiom, ax ≠ .replacement → SatisfiesZFCAxiom M ax := Iff.rfl

/-- `M : ZFSet.{u}` satisfies full $\mathrm{ZFC}$ (all nine axioms and first-order schemas). -/
def SatisfiesZFC (M : ZFSet.{u}) : Prop :=
  ∀ ax : ZFCAxiom, SatisfiesZFCAxiom M ax

/-- Unfolding equation for `ZFSet.SatisfiesZFC`. -/
theorem satisfiesZFC_def (M : ZFSet.{u}) :
    SatisfiesZFC M = ∀ ax : ZFCAxiom, SatisfiesZFCAxiom M ax := rfl

/-- Characterization of `ZFSet.SatisfiesZFC` by satisfaction of every $\mathrm{ZFC}$ axiom. -/
@[simp, grind =]
theorem satisfiesZFC_iff {M : ZFSet.{u}} :
    SatisfiesZFC M ↔ ∀ ax : ZFCAxiom, SatisfiesZFCAxiom M ax := Iff.rfl

/-- Every model of $\mathrm{ZC}$ is a model of $\mathrm{Z}$. -/
theorem SatisfiesZC.satisfiesZ {M : ZFSet.{u}} (h : SatisfiesZC M) : SatisfiesZ M :=
  fun ax hrep _ ↦ h ax hrep

/-- Every model of $\mathrm{ZFC}$ is a model of $\mathrm{ZC}$. -/
theorem SatisfiesZFC.satisfiesZC {M : ZFSet.{u}} (h : SatisfiesZFC M) : SatisfiesZC M :=
  fun ax _ ↦ h ax

/-- Every model of $\mathrm{ZFC}$ is a model of $\mathrm{Z}$. -/
theorem SatisfiesZFC.satisfiesZ {M : ZFSet.{u}} (h : SatisfiesZFC M) : SatisfiesZ M :=
  h.satisfiesZC.satisfiesZ

/-! ### Axiom satisfaction in transitive sets and limit stages $V_\alpha$ -/

section StageAxioms

/-- Every transitive set `M : ZFSet.{u}` satisfies Extensionality. -/
theorem satisfiesZFCAxiom_extensionality_of_isTransitive {M : ZFSet.{u}} (hM : M.IsTransitive) :
    SatisfiesZFCAxiom M .extensionality := by
  intro x hx y hy hxy
  exact ZFSet.ext fun z ↦
    ⟨fun hzx ↦ (hxy z (hM.mem_trans hzx hx)).mp hzx,
     fun hzy ↦ (hxy z (hM.mem_trans hzy hy)).mpr hzy⟩

/-- Every transitive set `M : ZFSet.{u}` satisfies Foundation. -/
theorem satisfiesZFCAxiom_foundation_of_isTransitive {M : ZFSet.{u}} (hM : M.IsTransitive) :
    SatisfiesZFCAxiom M .foundation := by
  intro x hx ⟨y₀, _, hy₀x⟩
  let S : Set ZFSet.{u} := {y : ZFSet.{u} | y ∈ x}
  have hS : S.Nonempty := ⟨y₀, hy₀x⟩
  let m : ZFSet.{u} := ZFSet.mem_wf.min S hS
  have hm_mem : m ∈ x := ZFSet.mem_wf.min_mem S hS
  refine ⟨m, hM.mem_trans hm_mem hx, hm_mem, fun z _ hzm hzx ↦ ?_⟩
  exact ZFSet.mem_wf.not_lt_min S hzx hzm

/-- Every cumulative stage `V_ α` satisfies the first-order Separation schema. -/
theorem satisfiesZFCAxiom_separation_vonNeumann (α : Ordinal.{u}) :
    SatisfiesZFCAxiom (V_ α) .separation := by
  intro n φ a p
  let P : ZFSet.{u} → Prop := fun z ↦
    ∃ hz : z ∈ V_ α, φ.Realize (Fin.cons ⟨z, hz⟩ p)
  let b : ZFSet.{u} := a.val.sep P
  have hb_mem : b ∈ V_ α := mem_vonNeumann_of_subset sep_subset a.property
  refine ⟨⟨b, hb_mem⟩, fun z ↦ ?_⟩
  simp only [b, mem_sep, P]
  exact ⟨fun ⟨hza, _, hφ⟩ ↦ ⟨hza, hφ⟩, fun ⟨hza, hφ⟩ ↦ ⟨hza, z.property, hφ⟩⟩

/-- Every limit stage `V_ α` satisfies Pairing. -/
theorem satisfiesZFCAxiom_pairing_vonNeumann_of_isSuccLimit {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) : SatisfiesZFCAxiom (V_ α) .pairing := by
  intro x hx y hy
  refine ⟨{x, y}, ?_, fun _ _ ↦ mem_pair⟩
  rw [mem_vonNeumann] at hx hy ⊢
  rw [rank_pair]
  exact max_lt (hα.succ_lt hx) (hα.succ_lt hy)

/-- Every cumulative stage `V_ α` satisfies Union. -/
theorem satisfiesZFCAxiom_union_vonNeumann (α : Ordinal.{u}) :
    SatisfiesZFCAxiom (V_ α) .union := by
  intro x hx
  have hux : ⋃₀ x ∈ V_ α := by
    rw [mem_vonNeumann] at hx ⊢
    exact (rank_sUnion_le x).trans_lt hx
  refine ⟨⋃₀ x, hux, fun z _ ↦ ?_⟩
  rw [mem_sUnion]
  exact ⟨fun ⟨y, hyx, hzy⟩ ↦ ⟨y, (isTransitive_vonNeumann α).mem_trans hyx hx, hyx, hzy⟩,
    fun ⟨y, _, hyx, hzy⟩ ↦ ⟨y, hyx, hzy⟩⟩

/-- Every limit stage `V_ α` satisfies Powerset. -/
theorem satisfiesZFCAxiom_powerset_vonNeumann_of_isSuccLimit {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) : SatisfiesZFCAxiom (V_ α) .powerset := by
  intro x hx
  have hpx : powerset x ∈ V_ α := by
    rw [mem_vonNeumann] at hx ⊢
    rw [rank_powerset]
    exact hα.succ_lt hx
  refine ⟨powerset x, hpx, fun z hz ↦ ?_⟩
  rw [mem_powerset, subset_def]
  exact ⟨fun h w _ hwz ↦ h hwz,
    fun h w hwz ↦ h w ((isTransitive_vonNeumann α).mem_trans hwz hz) hwz⟩

/-- Every stage `V_ α` with `ω < α` satisfies Infinity (witnessed by `ZFSet.omega`). -/
theorem satisfiesZFCAxiom_infinity_vonNeumann_of_omega0_lt {α : Ordinal.{u}}
    (hα : Ordinal.omega0 < α) : SatisfiesZFCAxiom (V_ α) .infinity := by
  have hω : ZFSet.omega.{u} ∈ V_ α := by
    rw [mem_vonNeumann, omega_eq_toZFSet_omega0, Ordinal.rank_toZFSet]
    exact hα
  have htrans := isTransitive_vonNeumann α
  refine ⟨ZFSet.omega, hω,
    ⟨∅, htrans.mem_trans omega_zero hω, omega_zero, fun z _ ↦ notMem_empty z⟩,
    fun x _ hx ↦ ⟨insert x x, htrans.mem_trans (omega_succ hx) hω, omega_succ hx,
      fun z _ ↦ by rw [mem_insert_iff, or_comm]⟩⟩

/-- Every limit stage `V_ α` satisfies the Axiom of Choice. -/
theorem satisfiesZFCAxiom_choice_vonNeumann_of_isSuccLimit {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) : SatisfiesZFCAxiom (V_ α) .choice := by
  have htrans := isTransitive_vonNeumann α
  have hpair : ∀ ⦃u v : ZFSet.{u}⦄, u ∈ V_ α → v ∈ V_ α → ({u, v} : ZFSet.{u}) ∈ V_ α := by
    intro u v hu hv
    rw [mem_vonNeumann] at hu hv ⊢
    rw [rank_pair]
    exact max_lt (hα.succ_lt hu) (hα.succ_lt hv)
  intro x hx hne
  let c : ZFSet.{u} → ZFSet.{u} := fun y ↦
    @dite _ (∃ z, z ∈ y) (Classical.dec _) (fun h ↦ Classical.choose h) (fun _ ↦ ∅)
  have hc : ∀ y ∈ x, c y ∈ y := fun y hyx ↦ by
    have hex : ∃ z, z ∈ y :=
      let ⟨z, _, hzy⟩ := hne y (htrans.mem_trans hyx hx) hyx; ⟨z, hzy⟩
    simpa [c, dite_eq_left hex] using Classical.choose_spec hex
  let mkPair : ZFSet.{u} → ZFSet.{u} := fun y ↦ ZFSet.pair y (c y)
  let f : ZFSet.{u} := @ZFSet.image mkPair (Classical.allZFSetDefinable _) x
  have hf_rank : f.rank ≤ Order.succ (Order.succ x.rank) := by
    rw [rank_le_iff]
    intro p hp
    obtain ⟨y, hyx, rfl⟩ := (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mp hp
    have hy_lt : y.rank < x.rank := rank_lt_of_mem hyx
    have hcy_lt : (c y).rank < x.rank := (rank_lt_of_mem (hc y hyx)).trans hy_lt
    have h1 : ({y} : ZFSet.{u}).rank ≤ x.rank := by
      rw [rank_singleton]
      exact Order.succ_le_of_lt hy_lt
    have h2 : ({y, c y} : ZFSet.{u}).rank ≤ x.rank := by
      rw [rank_pair]
      exact max_le (Order.succ_le_of_lt hy_lt) (Order.succ_le_of_lt hcy_lt)
    have hpair_le : (ZFSet.pair y (c y)).rank ≤ Order.succ x.rank := by
      rw [ZFSet.pair, rank_pair]
      exact max_le (Order.succ_le_succ h1) (Order.succ_le_succ h2)
    exact hpair_le.trans_lt (Order.lt_succ _)
  have hf_mem : f ∈ V_ α := by
    rw [mem_vonNeumann] at hx ⊢
    exact hf_rank.trans_lt (hα.succ_lt (hα.succ_lt hx))
  refine ⟨f, hf_mem, ?_, ?_, ?_⟩
  · intro p hpM hpf
    obtain ⟨y, hyx, rfl⟩ := (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mp hpf
    have hyM : y ∈ V_ α := htrans.mem_trans hyx hx
    have hcyM : c y ∈ V_ α := htrans.mem_trans (hc y hyx) hyM
    exact ⟨y, hyM, hyx, c y, hcyM, hc y hyx,
      (relKuratowskiPair_iff_eq_pair htrans hpair hpM hyM hcyM).mpr rfl⟩
  · intro y hyM hyx
    have hcyM : c y ∈ V_ α := htrans.mem_trans (hc y hyx) hyM
    have hpf : mkPair y ∈ f :=
      (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mpr ⟨y, hyx, rfl⟩
    have hpM : mkPair y ∈ V_ α := htrans.mem_trans hpf hf_mem
    exact ⟨c y, hcyM, hc y hyx, mkPair y, hpM, hpf,
      (relKuratowskiPair_iff_eq_pair htrans hpair hpM hyM hcyM).mpr rfl⟩
  · intro y hyM z₁ hz₁M z₂ hz₂M p₁ hp₁M p₂ hp₂M hp₁f hp₂f h1 h2
    obtain ⟨y₁, -, rfl⟩ := (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mp hp₁f
    obtain ⟨y₂, -, rfl⟩ := (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mp hp₂f
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp
      ((relKuratowskiPair_iff_eq_pair htrans hpair hp₁M hyM hz₁M).mp h1).symm
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp
      ((relKuratowskiPair_iff_eq_pair htrans hpair hp₂M hyM hz₂M).mp h2).symm
    rfl

/-- For every limit ordinal `α > ω`, `V_ α` satisfies every $\mathrm{ZFC}$ axiom except possibly
Replacement. -/
theorem satisfiesZFCAxiom_vonNeumann_of_omega0_lt_isSuccLimit {α : Ordinal.{u}}
    (hlim : Order.IsSuccLimit α) (hω : Ordinal.omega0 < α) :
    ∀ ax : ZFCAxiom, ax ≠ .replacement → SatisfiesZFCAxiom (V_ α) ax := by
  intro ax hne
  cases ax with
  | extensionality =>
      exact satisfiesZFCAxiom_extensionality_of_isTransitive (isTransitive_vonNeumann α)
  | foundation =>
      exact satisfiesZFCAxiom_foundation_of_isTransitive (isTransitive_vonNeumann α)
  | pairing => exact satisfiesZFCAxiom_pairing_vonNeumann_of_isSuccLimit hlim
  | union => exact satisfiesZFCAxiom_union_vonNeumann α
  | powerset => exact satisfiesZFCAxiom_powerset_vonNeumann_of_isSuccLimit hlim
  | infinity => exact satisfiesZFCAxiom_infinity_vonNeumann_of_omega0_lt hω
  | separation => exact satisfiesZFCAxiom_separation_vonNeumann α
  | replacement => exact (hne rfl).elim
  | choice => exact satisfiesZFCAxiom_choice_vonNeumann_of_isSuccLimit hlim

/-- **Kunen's $\mathrm{ZC}$ Model Theorem**: for every limit ordinal `γ > ω`, the stage `V_ γ`
satisfies Zermelo set theory with Choice ($\mathrm{ZC}$). -/
theorem satisfiesZC_vonNeumann_of_omega0_lt_isSuccLimit {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) (hω : Ordinal.omega0 < γ) :
    SatisfiesZC (V_ γ) :=
  satisfiesZFCAxiom_vonNeumann_of_omega0_lt_isSuccLimit hlim hω

/-- **Kunen's $\mathrm{Z}$ Model Theorem**: for every limit ordinal `γ > ω`, the stage `V_ γ`
satisfies Zermelo set theory ($\mathrm{Z}$). -/
theorem satisfiesZ_vonNeumann_of_omega0_lt_isSuccLimit {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) (hω : Ordinal.omega0 < γ) :
    SatisfiesZ (V_ γ) :=
  (satisfiesZC_vonNeumann_of_omega0_lt_isSuccLimit hlim hω).satisfiesZ

end StageAxioms

/-! ### Grothendieck universes, full $\mathrm{ZFC}$, and the complete theory of $V_\omega$ -/

section GrothendieckAndHF

/-- Every Grothendieck universe `U` satisfies the first-order Replacement schema. -/
theorem satisfiesZFCAxiom_replacement_of_isGrothendieckUniverse {U : ZFSet.{u}}
    [IsGrothendieckUniverse U] : SatisfiesZFCAxiom U .replacement := by
  intro n φ a p hfunc
  let dom : ZFSet.{u} := a.val.sep fun x ↦
    ∃ hx : x ∈ U, ∃ y : U.toSubstructure, φ.Realize (Fin.cons ⟨x, hx⟩ (Fin.cons y p))
  have hdomU : dom ∈ U := IsGrothendieckUniverse.sep_mem _ a.property
  let g : ZFSet.{u} → ZFSet.{u} := fun x ↦
    @dite _ (∃ hx : x ∈ U, ∃ y : U.toSubstructure, φ.Realize (Fin.cons ⟨x, hx⟩ (Fin.cons y p)))
      (Classical.dec _) (fun h ↦ (Classical.choose h.2).val) (fun _ ↦ ∅)
  let b : ZFSet.{u} := @ZFSet.image g (Classical.allZFSetDefinable _) dom
  have hbU : b ∈ U := by
    refine @IsGrothendieckUniverse.image_mem U _ g (Classical.allZFSetDefinable _) dom hdomU
      fun x hxdom ↦ ?_
    have hex := (mem_sep.mp hxdom).2
    have hmem : (Classical.choose hex.2).val ∈ U := (Classical.choose hex.2).property
    simpa [g, dite_eq_left hex] using hmem
  refine ⟨⟨b, hbU⟩, fun y ↦ ?_⟩
  rw [@ZFSet.mem_image g (Classical.allZFSetDefinable _)]
  constructor
  · rintro ⟨x, hxdom, hgxy⟩
    obtain ⟨hxa, hex⟩ := mem_sep.mp hxdom
    have hch_eq : (Classical.choose hex.2).val = y.val := by
      simpa [g, dite_eq_left hex] using hgxy
    have hch_sub : Classical.choose hex.2 = y := Subtype.ext hch_eq
    exact ⟨⟨x, hex.1⟩, hxa, hch_sub ▸ Classical.choose_spec hex.2⟩
  · rintro ⟨x, hxa, hφ⟩
    have hex : ∃ hx : x.val ∈ U, ∃ y' : U.toSubstructure,
        φ.Realize (Fin.cons ⟨x.val, hx⟩ (Fin.cons y' p)) := ⟨x.property, y, hφ⟩
    refine ⟨x.val, mem_sep.mpr ⟨hxa, hex⟩, ?_⟩
    have heq : Classical.choose hex.2 = y :=
      hfunc x hxa (Classical.choose hex.2) y (Classical.choose_spec hex.2) hφ
    simpa [g, dite_eq_left hex] using congrArg Subtype.val heq

/-- Every uncountable Grothendieck universe (`ZFSet.omega ∈ U`) satisfies all nine $\mathrm{ZFC}$
axioms. -/
theorem satisfiesZFC_of_isGrothendieckUniverse_of_omega_mem {U : ZFSet.{u}}
    [IsGrothendieckUniverse U] (hω : ZFSet.omega.{u} ∈ U) : SatisfiesZFC U := by
  have hU_eq : U = V_ U.rank := IsGrothendieckUniverse.eq_vonNeumann_rank
  have hω_lt : Ordinal.omega0 < U.rank := by
    have hlt := rank_lt_of_mem hω
    rwa [omega_eq_toZFSet_omega0, Ordinal.rank_toZFSet] at hlt
  have hlim : Order.IsSuccLimit U.rank :=
    ⟨not_isMin_of_lt (Ordinal.omega0_pos.trans hω_lt), IsGrothendieckUniverse.isSuccPrelimit_rank⟩
  intro ax
  by_cases hrep : ax = .replacement
  · subst hrep
    exact satisfiesZFCAxiom_replacement_of_isGrothendieckUniverse
  · rw [hU_eq]
    exact satisfiesZFCAxiom_vonNeumann_of_omega0_lt_isSuccLimit hlim hω_lt ax hrep

/-- **Inaccessible ZFC Model Theorem**: for every strongly inaccessible cardinal `κ`, the stage
`V_ κ.ord` satisfies all nine $\mathrm{ZFC}$ axioms. -/
theorem satisfiesZFC_vonNeumann_ord_of_isInaccessible {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : SatisfiesZFC (V_ κ.ord) :=
  @satisfiesZFC_of_isGrothendieckUniverse_of_omega_mem (V_ κ.ord)
    hκ.isGrothendieckUniverse_vonNeumann_ord hκ.omega_mem_vonNeumann_ord

/-- **Universe-Lift ZFC Model Theorem**: unconditionally in `ZFSet.{u + 1}`, the lifted stage
`V_ Ordinal.univ.{u, u + 1}` satisfies all nine $\mathrm{ZFC}$ axioms. -/
theorem satisfiesZFC_vonNeumann_univ : SatisfiesZFC (V_ Ordinal.univ.{u, u + 1}) :=
  satisfiesZFC_of_isGrothendieckUniverse_of_omega_mem omega_mem_vonNeumann_univ

/-- The hereditarily finite universe `V_ ω` fails the Axiom of Infinity. -/
theorem not_satisfiesZFCAxiom_vonNeumann_omega0_infinity :
    ¬ SatisfiesZFCAxiom (V_ Ordinal.omega0.{u}) .infinity := by
  rintro ⟨I, hI, ⟨e, heM, heI, he_empty⟩, hstep⟩
  have htrans := isTransitive_vonNeumann Ordinal.omega0.{u}
  have he_eq : e = ∅ := ZFSet.ext fun z ↦ by
    simp only [notMem_empty, iff_false]
    exact fun hze ↦ he_empty z (htrans.mem_trans hze heM) hze
  have hnat : ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ I := by
    intro n
    induction n with
    | zero =>
        simpa [Ordinal.toZFSet_zero, he_eq] using heI
    | succ n ih =>
        have hnM : (n : Ordinal.{u}).toZFSet ∈ V_ Ordinal.omega0.{u} :=
          htrans.mem_trans ih hI
        obtain ⟨s, hsM, hsI, hs_mem⟩ := hstep _ hnM ih
        have hs_eq : s = insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet := by
          apply ZFSet.ext
          intro z
          rw [mem_insert_iff, or_comm]
          refine ⟨fun hzs ↦ (hs_mem z (htrans.mem_trans hzs hsM)).mp hzs, fun hz ↦ ?_⟩
          have hzM : z ∈ V_ Ordinal.omega0.{u} :=
            hz.elim (fun h ↦ htrans.mem_trans h hnM) (fun h ↦ h ▸ hnM)
          exact (hs_mem z hzM).mpr hz
        rw [Nat.cast_succ, Ordinal.toZFSet_add_one, ← hs_eq]
        exact hsI
  have hle : Ordinal.omega0.{u} ≤ I.rank := by
    rw [Ordinal.omega0_le]
    intro n
    have hlt := rank_lt_of_mem (hnat n)
    rw [Ordinal.rank_toZFSet] at hlt
    exact hlt.le
  exact (not_lt_of_ge hle) (mem_vonNeumann.mp hI)

/-- **Complete ZFC Axiom Classification of $V_\omega$**: `V_ ω` satisfies a $\mathrm{ZFC}$ axiom
if and only if it is not the Axiom of Infinity. -/
theorem satisfiesZFCAxiom_vonNeumann_omega0_iff (ax : ZFCAxiom) :
    SatisfiesZFCAxiom (V_ Ordinal.omega0.{u}) ax ↔ ax ≠ .infinity := by
  constructor
  · rintro h rfl
    exact not_satisfiesZFCAxiom_vonNeumann_omega0_infinity h
  · intro hne
    cases ax with
    | extensionality =>
        exact satisfiesZFCAxiom_extensionality_of_isTransitive (isTransitive_vonNeumann _)
    | foundation =>
        exact satisfiesZFCAxiom_foundation_of_isTransitive (isTransitive_vonNeumann _)
    | pairing =>
        exact satisfiesZFCAxiom_pairing_vonNeumann_of_isSuccLimit Ordinal.isSuccLimit_omega0
    | union => exact satisfiesZFCAxiom_union_vonNeumann _
    | powerset =>
        exact satisfiesZFCAxiom_powerset_vonNeumann_of_isSuccLimit Ordinal.isSuccLimit_omega0
    | infinity => exact (hne rfl).elim
    | separation => exact satisfiesZFCAxiom_separation_vonNeumann _
    | replacement => exact satisfiesZFCAxiom_replacement_of_isGrothendieckUniverse
    | choice =>
        exact satisfiesZFCAxiom_choice_vonNeumann_of_isSuccLimit Ordinal.isSuccLimit_omega0

/-- Negative witness: `V_ ω` does not satisfy Zermelo set theory $\mathrm{Z}$. -/
theorem not_satisfiesZ_vonNeumann_omega0 : ¬ SatisfiesZ (V_ Ordinal.omega0.{u}) := fun h ↦
  not_satisfiesZFCAxiom_vonNeumann_omega0_infinity (h .infinity (by decide) (by decide))

end GrothendieckAndHF

/-! ### Failure of first-order Replacement in $V_{\omega + \omega}$ -/

section ReplacementFailure

private abbrev fVar {n : ℕ} (i : Fin 3) : Language.setTheory.Term (Fin 3 ⊕ Fin n) :=
  Term.var (Sum.inl i)

private abbrev bVar {n : ℕ} (j : Fin n) : Language.setTheory.Term (Fin 3 ⊕ Fin n) :=
  Term.var (Sum.inr j)

private abbrev memF {n : ℕ} (t₁ t₂ : Language.setTheory.Term (Fin 3 ⊕ Fin n)) :
    Language.setTheory.BoundedFormula (Fin 3) n :=
  Language.setTheory.memSymb.boundedFormula₂ t₁ t₂

private abbrev eqF {n : ℕ} (t₁ t₂ : Language.setTheory.Term (Fin 3 ⊕ Fin n)) :
    Language.setTheory.BoundedFormula (Fin 3) n :=
  BoundedFormula.equal t₁ t₂

/-- First-order $\mathcal{L}_\in$-formula stating that free variable `1` (`y`) is transitive. -/
private def isTransFormula : Language.setTheory.Formula (Fin 3) :=
  (((memF (bVar 0) (fVar 1)).imp
    ((memF (bVar 1) (bVar 0)).imp (memF (bVar 1) (fVar 1)))).all).all

/-- First-order $\mathcal{L}_\in$-formula stating that membership is transitive on `y`. -/
private def isMemTransFormula : Language.setTheory.Formula (Fin 3) :=
  ((((memF (bVar 0) (fVar 1)).imp
    ((memF (bVar 1) (fVar 1)).imp
      ((memF (bVar 2) (fVar 1)).imp
        ((memF (bVar 0) (bVar 1)).imp
          ((memF (bVar 1) (bVar 2)).imp (memF (bVar 0) (bVar 2))))))).all).all).all

/-- First-order $\mathcal{L}_\in$-formula stating `p ⊆ y` (`fVar 2 ⊆ fVar 1`). -/
private def subsetPFormula : Language.setTheory.Formula (Fin 3) :=
  ((memF (bVar 0) (fVar 2)).imp (memF (bVar 0) (fVar 1))).all

/-- Left-totality and left-uniqueness of a matching `f` (`bVar 0`) on `x` (`fVar 0`). -/
private def matchLeftFormula : Language.setTheory.BoundedFormula (Fin 3) 1 :=
  ((memF (bVar 1) (fVar 0)).imp
    ((memF (bVar 2) (bVar 0) ⊓ memF (bVar 1) (bVar 2) ⊓
      ((memF (bVar 3) (bVar 0)).imp
        ((memF (bVar 1) (bVar 3)).imp (eqF (bVar 3) (bVar 2)))).all).ex)).all

/-- Right-totality and right-uniqueness of a matching `f` (`bVar 0`) on `y \ p`. -/
private def matchRightFormula : Language.setTheory.BoundedFormula (Fin 3) 1 :=
  ((memF (bVar 1) (fVar 1)).imp
    ((memF (bVar 1) (fVar 2)).not.imp
      ((memF (bVar 2) (bVar 0) ⊓ memF (bVar 1) (bVar 2) ⊓
        ((memF (bVar 3) (bVar 0)).imp
          ((memF (bVar 1) (bVar 3)).imp (eqF (bVar 3) (bVar 2)))).all).ex))).all

/-- Each edge `e ∈ f` contains a unique element of `x` and a unique element of `y \ p`. -/
private def matchEdgeFormula : Language.setTheory.BoundedFormula (Fin 3) 1 :=
  ((memF (bVar 1) (bVar 0)).imp
    (((memF (bVar 2) (fVar 0) ⊓ memF (bVar 2) (bVar 1) ⊓
        ((memF (bVar 3) (fVar 0)).imp
          ((memF (bVar 3) (bVar 1)).imp (eqF (bVar 3) (bVar 2)))).all).ex) ⊓
     ((memF (bVar 2) (fVar 1) ⊓ (memF (bVar 2) (fVar 2)).not ⊓ memF (bVar 2) (bVar 1) ⊓
        ((memF (bVar 3) (fVar 1)).imp
          ((memF (bVar 3) (fVar 2)).not.imp
            ((memF (bVar 3) (bVar 1)).imp (eqF (bVar 3) (bVar 2))))).all).ex))).all

/-- First-order $\mathcal{L}_\in$-formula with free variables `(x, y, p)` defining
"$y$ is a von Neumann ordinal containing $p$, and there exists a matching between $x$ and
$y \setminus p$". On `(V_ (ω + ω), ∈)` with parameter `p = ω` and `x ∈ ω`, this defines the graph
of `n ↦ ω + n`. -/
private def omegaAddMatchingFormula : Language.setTheory.Formula (Fin 3) :=
  isTransFormula ⊓ isMemTransFormula ⊓ subsetPFormula ⊓
    (matchLeftFormula ⊓ matchRightFormula ⊓ matchEdgeFormula).ex

private lemma realize_memF {S : Language.setTheory.Substructure ZFSet.{u}} {n : ℕ}
    {v : Fin 3 → S} {xs : Fin n → S} {t₁ t₂ : Language.setTheory.Term (Fin 3 ⊕ Fin n)} :
    (memF t₁ t₂).Realize v xs ↔
      (t₁.realize (Sum.elim v xs)).val ∈ (t₂.realize (Sum.elim v xs)).val := by
  simp [memF, BoundedFormula.realize_rel₂, relMap_substructure_memSymb]

private lemma realize_omegaAddMatchingFormula_iff
    {S : Language.setTheory.Substructure ZFSet.{u}} (x y p : S) :
    omegaAddMatchingFormula.Realize (Fin.cons x (Fin.cons y ![p])) ↔
      (∀ u w : S, u.val ∈ y.val → w.val ∈ u.val → w.val ∈ y.val) ∧
      (∀ a b c : S, a.val ∈ y.val → b.val ∈ y.val → c.val ∈ y.val → a.val ∈ b.val →
          b.val ∈ c.val → a.val ∈ c.val) ∧
      (∀ z : S, z.val ∈ p.val → z.val ∈ y.val) ∧
      ∃ f : S,
        (∀ a : S, a.val ∈ x.val → ∃ e : S, (e.val ∈ f.val ∧ a.val ∈ e.val) ∧
          ∀ e' : S, e'.val ∈ f.val → a.val ∈ e'.val → e' = e) ∧
        (∀ b : S, b.val ∈ y.val → b.val ∉ p.val → ∃ e : S, (e.val ∈ f.val ∧ b.val ∈ e.val) ∧
          ∀ e' : S, e'.val ∈ f.val → b.val ∈ e'.val → e' = e) ∧
        (∀ e : S, e.val ∈ f.val →
          (∃ a : S, (a.val ∈ x.val ∧ a.val ∈ e.val) ∧ ∀ a' : S, a'.val ∈ x.val →
              a'.val ∈ e.val → a' = a) ∧
          (∃ b : S, ((b.val ∈ y.val ∧ b.val ∉ p.val) ∧ b.val ∈ e.val) ∧
            ∀ b' : S, b'.val ∈ y.val → b'.val ∉ p.val → b'.val ∈ e.val → b' = b)) := by
  simp only [Formula.Realize, omegaAddMatchingFormula, isTransFormula, isMemTransFormula,
    subsetPFormula, matchLeftFormula, matchRightFormula, matchEdgeFormula,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_not,
    realize_memF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc, Fin.cons, and_assoc]
  rfl

private lemma omega0_add_nat_lt_omega0_add_omega0 (n : ℕ) :
    Ordinal.omega0.{u} + (n : Ordinal.{u}) < Ordinal.omega0.{u} + Ordinal.omega0.{u} :=
  (add_lt_add_iff_left Ordinal.omega0.{u}).mpr (Ordinal.natCast_lt_omega0 n)

private lemma toZFSet_omega0_add_nat_mem (n : ℕ) :
    (Ordinal.omega0.{u} + (n : Ordinal.{u})).toZFSet ∈
      V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u}) := by
  rw [mem_vonNeumann, Ordinal.rank_toZFSet]
  exact omega0_add_nat_lt_omega0_add_omega0 n

private lemma omega_mem_vonNeumann_omega0_add_omega0 :
    ZFSet.omega.{u} ∈ V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u}) := by
  rw [mem_vonNeumann, omega_eq_toZFSet_omega0, Ordinal.rank_toZFSet]
  exact lt_add_of_pos_right Ordinal.omega0.{u} Ordinal.omega0_pos

private lemma isSuccLimit_omega0_add_omega0 :
    Order.IsSuccLimit (Ordinal.omega0.{u} + Ordinal.omega0.{u}) :=
  Ordinal.isSuccLimit_add Ordinal.omega0.{u} Ordinal.isSuccLimit_omega0

private lemma omegaAddMatching_unique {n : ℕ}
    {y : (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})).toSubstructure}
    (hφ : omegaAddMatchingFormula.Realize
      (Fin.cons ⟨(n : Ordinal.{u}).toZFSet,
          (isTransitive_vonNeumann _).mem_trans
            (mem_omega_iff.mpr ⟨n, rfl⟩) omega_mem_vonNeumann_omega0_add_omega0⟩
        (Fin.cons y ![⟨ZFSet.omega.{u}, omega_mem_vonNeumann_omega0_add_omega0⟩]))) :
    y.val = (Ordinal.omega0.{u} + (n : Ordinal.{u})).toZFSet := by
  let M := V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})
  have htransM : M.IsTransitive := isTransitive_vonNeumann _
  have hM_cls : IsTransitiveClass (M : Set ZFSet.{u}) := instIsTransitiveClassVonNeumann _
  obtain ⟨htransF, hmemTransF, hsubP, f, hL, hR, hE⟩ :=
    (realize_omegaAddMatchingFormula_iff _ _ _).mp hφ
  have hy_ord : y.val.IsOrdinal :=
    (hM_cls.relativized_isOrdinal_iff_isOrdinal y.property).mp
      ⟨fun u huM huy w hwM hwu ↦ htransF ⟨u, huM⟩ ⟨w, hwM⟩ huy hwu,
       fun a haM hay b hbM hby c hcM hcy hab hbc ↦
         hmemTransF ⟨a, haM⟩ ⟨b, hbM⟩ ⟨c, hcM⟩ hay hby hcy hab hbc⟩
  have hω_sub_y : ZFSet.omega.{u} ⊆ y.val := fun z hzω ↦
    hsubP ⟨z, htransM.mem_trans hzω omega_mem_vonNeumann_omega0_add_omega0⟩ hzω
  let α : Ordinal.{u} := y.val.rank
  have hy_eq : α.toZFSet = y.val := hy_ord.toZFSet_rank_eq
  have hω_le_α : Ordinal.omega0.{u} ≤ α := by
    rw [← Ordinal.toZFSet_subset_toZFSet_iff, ← omega_eq_toZFSet_omega0, hy_eq]
    exact hω_sub_y
  let δ : Ordinal.{u} := α - Ordinal.omega0.{u}
  have hα_eq : Ordinal.omega0.{u} + δ = α := Ordinal.add_sub_cancel_of_le hω_le_α
  let A := {a : ZFSet.{u} // a ∈ (n : Ordinal.{u}).toZFSet}
  let B := {b : ZFSet.{u} // b ∈ y.val ∧ b ∉ ZFSet.omega.{u}}
  have hL' : ∀ a : A, ∃! e : M.toSubstructure, e.val ∈ f.val ∧ a.val ∈ e.val := fun a ↦ by
    have haM : a.val ∈ M := mem_vonNeumann.mpr <| (rank_lt_of_mem a.property).trans <| by
      rw [Ordinal.rank_toZFSet]
      exact (Ordinal.natCast_lt_omega0 n).trans (lt_add_of_pos_right _ Ordinal.omega0_pos)
    obtain ⟨e, he, hu⟩ := hL ⟨a.val, haM⟩ a.property
    exact ⟨e, he, fun e' ⟨he'f, hae'⟩ ↦ hu e' he'f hae'⟩
  have hR' : ∀ b : B, ∃! e : M.toSubstructure, e.val ∈ f.val ∧ b.val ∈ e.val := fun b ↦ by
    obtain ⟨e, he, hu⟩ :=
        hR ⟨b.val, htransM.mem_trans b.property.1 y.property⟩ b.property.1 b.property.2
    exact ⟨e, he, fun e' ⟨he'f, hbe'⟩ ↦ hu e' he'f hbe'⟩
  have hE' : ∀ e : M.toSubstructure, e.val ∈ f.val →
      (∃! a : A, a.val ∈ e.val) ∧ (∃! b : B, b.val ∈ e.val) := fun e hef ↦ by
    obtain ⟨⟨a, ⟨hax, hae⟩, hua⟩, ⟨b, ⟨⟨hby, hbω⟩, hbe⟩, hub⟩⟩ := hE e hef
    exact ⟨⟨⟨a.val, hax⟩, hae, fun a' ha'e ↦
        Subtype.ext (congrArg (fun x : M.toSubstructure ↦ x.val)
          (hua ⟨a'.val, htransM.mem_trans ha'e e.property⟩ a'.property ha'e))⟩,
      ⟨⟨b.val, hby, hbω⟩, hbe, fun b' hb'e ↦
        Subtype.ext (congrArg (fun x : M.toSubstructure ↦ x.val)
          (hub ⟨b'.val, htransM.mem_trans hb'e e.property⟩ b'.property.1 b'.property.2 hb'e))⟩⟩
  let eOfA : A → M.toSubstructure := fun a ↦ Classical.choose (hL' a)
  let eOfB : B → M.toSubstructure := fun b ↦ Classical.choose (hR' b)
  let toB : A → B := fun a ↦ Classical.choose (hE' (eOfA a) (Classical.choose_spec (hL' a)).1.1).2
  let toA : B → A := fun b ↦ Classical.choose (hE' (eOfB b) (Classical.choose_spec (hR' b)).1.1).1
  have hAB : Equiv A B :=
    { toFun := toB
      invFun := toA
      left_inv := fun a ↦ by
        have hLa := Classical.choose_spec (hL' a)
        have hEa := Classical.choose_spec (hE' (eOfA a) hLa.1.1).2
        have hRb := Classical.choose_spec (hR' (toB a))
        have he_eq : eOfB (toB a) = eOfA a := (hRb.2 (eOfA a) ⟨hLa.1.1, hEa.1⟩).symm
        exact ((Classical.choose_spec (hE' (eOfB (toB a)) hRb.1.1).1).2 a
          (he_eq.symm ▸ hLa.1.2)).symm
      right_inv := fun b ↦ by
        have hRb := Classical.choose_spec (hR' b)
        have hEb := Classical.choose_spec (hE' (eOfB b) hRb.1.1).1
        have hLa := Classical.choose_spec (hL' (toA b))
        have he_eq : eOfA (toA b) = eOfB b := (hLa.2 (eOfB b) ⟨hRb.1.1, hEb.1⟩).symm
        exact ((Classical.choose_spec (hE' (eOfA (toA b)) hLa.1.1).2).2 b
          (he_eq.symm ▸ hRb.1.2)).symm }
  have hA_eq : A ≃ Set.Iio (n : Ordinal.{u}) :=
    { toFun := fun a ↦ ⟨a.val.rank, by
        obtain ⟨γ, hγn, hγa⟩ := Ordinal.mem_toZFSet_iff.mp a.property
        rwa [← hγa, Ordinal.rank_toZFSet]⟩
      invFun := fun γ ↦ ⟨γ.val.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (Set.mem_Iio.mp γ.property)⟩
      left_inv := fun a ↦ Subtype.ext <| by
        obtain ⟨γ, _, hγa⟩ := Ordinal.mem_toZFSet_iff.mp a.property
        dsimp only
        rw [← hγa, Ordinal.rank_toZFSet]
      right_inv := fun γ ↦ Subtype.ext (Ordinal.rank_toZFSet γ.val) }
  have hB_eq : Set.Iio δ ≃ B :=
    { toFun := fun γ ↦ ⟨(Ordinal.omega0.{u} + γ.val).toZFSet,
        by
          rw [← hy_eq, ← hα_eq, Ordinal.toZFSet_mem_toZFSet_iff]
          exact (add_lt_add_iff_left Ordinal.omega0.{u}).mpr (Set.mem_Iio.mp γ.property),
        by
          rw [omega_eq_toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff]
          exact not_lt_of_ge le_self_add⟩
      invFun := fun b ↦ ⟨b.val.rank - Ordinal.omega0.{u}, by
        have hb_mem : b.val ∈ α.toZFSet := hy_eq.symm ▸ b.property.1
        obtain ⟨β, hβα, hβb⟩ := Ordinal.mem_toZFSet_iff.mp hb_mem
        have hω_le_β : Ordinal.omega0.{u} ≤ β := by_contra fun hlt ↦
          b.property.2 (hβb ▸ (omega_eq_toZFSet_omega0.symm ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_not_ge hlt)))
        rw [← hβb, Ordinal.rank_toZFSet]
        exact (add_lt_add_iff_left Ordinal.omega0.{u}).mp
          (by rw [Ordinal.add_sub_cancel_of_le hω_le_β, hα_eq]; exact hβα)⟩
      left_inv := fun γ ↦ Subtype.ext <| by simp [Ordinal.rank_toZFSet]
      right_inv := fun b ↦ Subtype.ext <| by
        have hb_mem : b.val ∈ α.toZFSet := hy_eq.symm ▸ b.property.1
        obtain ⟨β, _, hβb⟩ := Ordinal.mem_toZFSet_iff.mp hb_mem
        have hω_le_β : Ordinal.omega0.{u} ≤ β := by_contra fun hlt ↦
          b.property.2 (hβb ▸ (omega_eq_toZFSet_omega0.symm ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_not_ge hlt)))
        dsimp only
        rw [← hβb, Ordinal.rank_toZFSet, Ordinal.add_sub_cancel_of_le hω_le_β] }
  have hcard' : δ.card = (n : Cardinal.{u}) := by
    have h1 : Cardinal.mk (Set.Iio δ) = Cardinal.mk (Set.Iio (n : Ordinal.{u})) :=
      Cardinal.mk_congr (hB_eq.trans (hAB.symm.trans hA_eq))
    have h2 : Cardinal.lift.{u + 1, u} δ.card = Cardinal.lift.{u + 1, u} ((n : Ordinal.{u}).card) :=
      by simpa [Ordinal.cardinalMk_Iio] using h1
    simpa [Ordinal.card_nat] using Cardinal.lift_injective.{u + 1, u} h2
  have hδ_lt_ω : δ < Ordinal.omega0.{u} := by_contra fun hge ↦
    (not_lt_of_ge (show Cardinal.aleph0.{u} ≤ (n : Cardinal.{u}) by
      rw [← hcard', ← Ordinal.card_omega0]
      exact Ordinal.card_le_card (le_of_not_gt hge))) (Cardinal.natCast_lt_aleph0 (n := n))
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hδ_lt_ω
  have hmn : m = n := by simpa [hm, Ordinal.card_nat] using hcard'
  rw [← hy_eq, ← hα_eq, hm, hmn]

private lemma omegaAddMatching_exists (n : ℕ) :
    omegaAddMatchingFormula.Realize
      (M := (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})).toSubstructure)
      (Fin.cons ⟨(n : Ordinal.{u}).toZFSet,
          (isTransitive_vonNeumann _).mem_trans
            (mem_omega_iff.mpr ⟨n, rfl⟩) omega_mem_vonNeumann_omega0_add_omega0⟩
        (Fin.cons ⟨(Ordinal.omega0.{u} + (n : Ordinal.{u})).toZFSet, toZFSet_omega0_add_nat_mem n⟩
          ![⟨ZFSet.omega.{u}, omega_mem_vonNeumann_omega0_add_omega0⟩])) := by
  let M := V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})
  have htransM : M.IsTransitive := isTransitive_vonNeumann _
  have hM_cls : IsTransitiveClass (M : Set ZFSet.{u}) := instIsTransitiveClassVonNeumann _
  let xn : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
  let yn : ZFSet.{u} := (Ordinal.omega0.{u} + (n : Ordinal.{u})).toZFSet
  have hxnM : xn ∈ M := htransM.mem_trans (mem_omega_iff.mpr ⟨n, rfl⟩)
    omega_mem_vonNeumann_omega0_add_omega0
  have hynM : yn ∈ M := toZFSet_omega0_add_nat_mem n
  have hord := (hM_cls.relativized_isOrdinal_iff_isOrdinal hynM).mpr (isOrdinal_toZFSet _)
  let edge : Fin n → ZFSet.{u} := fun k ↦
    ({(k.val : Ordinal.{u}).toZFSet, (Ordinal.omega0.{u} +
        (k.val : Ordinal.{u})).toZFSet} : ZFSet.{u})
  let f : ZFSet.{u} := ZFSet.range edge
  have hf_mem : f ∈ M := by
    rw [mem_vonNeumann]
    have hle : f.rank ≤ Ordinal.omega0.{u} + ((n + 1 : ℕ) : Ordinal.{u}) := by
      rw [rank_le_iff]
      intro e he
      obtain ⟨k, rfl⟩ := mem_range.mp he
      rw [rank_pair, Ordinal.rank_toZFSet, Ordinal.rank_toZFSet]
      have hk1 : Order.succ (k.val : Ordinal.{u}) <
          Ordinal.omega0.{u} + ((n + 1 : ℕ) : Ordinal.{u}) := by
        have hlt : (k.val : Ordinal.{u}) + 1 < Ordinal.omega0.{u} := by
          simpa [Nat.cast_add] using Ordinal.natCast_lt_omega0 (k.val + 1)
        rw [Order.succ_eq_add_one]
        exact hlt.trans_le le_self_add
      have hk2 : Order.succ (Ordinal.omega0.{u} + (k.val : Ordinal.{u})) <
          Ordinal.omega0.{u} + ((n + 1 : ℕ) : Ordinal.{u}) := by
        rw [Order.succ_eq_add_one, add_assoc]
        refine (add_lt_add_iff_left Ordinal.omega0.{u}).mpr ?_
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact Nat.cast_lt.mpr (Nat.succ_lt_succ k.isLt)
      exact max_lt hk1 hk2
    exact hle.trans_lt (omega0_add_nat_lt_omega0_add_omega0 (n + 1))
  have hedge_not_om : ∀ k : Fin n,
      (Ordinal.omega0.{u} + (k.val : Ordinal.{u})).toZFSet ∉ ZFSet.omega.{u} := fun k ↦ by
    rw [omega_eq_toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff]
    exact not_lt_of_ge le_self_add
  have hedge_not_xn : ∀ k : Fin n,
      (Ordinal.omega0.{u} + (k.val : Ordinal.{u})).toZFSet ∉ xn := fun k ↦ by
    rw [Ordinal.toZFSet_mem_toZFSet_iff]
    exact not_lt_of_ge ((Ordinal.natCast_lt_omega0 n).le.trans le_self_add)
  rw [realize_omegaAddMatchingFormula_iff]
  refine ⟨fun u w huy hwu ↦ hord.1 u.val u.property huy w.val w.property hwu,
    fun a b c hay hby hcy hab hbc ↦ hord.2 a.val a.property hay b.val b.property hby c.val
        c.property hcy hab hbc,
    fun z hzω ↦ (Ordinal.toZFSet_subset_toZFSet_iff.mpr le_self_add)
      (omega_eq_toZFSet_omega0 ▸ hzω),
    ⟨f, hf_mem⟩, ?_, ?_, ?_⟩
  · intro a hax
    obtain ⟨γ, hγn, hγa⟩ := Ordinal.mem_toZFSet_iff.mp hax
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hγn.trans (Ordinal.natCast_lt_omega0 n))
    have hkn : k < n := Nat.cast_lt.mp hγn
    refine ⟨⟨edge ⟨k, hkn⟩, htransM.mem_trans (mem_range.mpr ⟨⟨k, hkn⟩, rfl⟩) hf_mem⟩,
      ⟨mem_range.mpr ⟨⟨k, hkn⟩, rfl⟩, by rw [← hγa]; exact mem_pair.mpr (Or.inl rfl)⟩,
      fun e' he'f hae' ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_range.mp he'f
    apply Subtype.ext
    rw [← hj] at hae' ⊢
    exact (mem_pair.mp hae').elim
      (fun h1 ↦ congrArg edge (Fin.ext (Nat.cast_injective
        (Ordinal.toZFSet_injective (h1.symm.trans hγa.symm)))))
      (fun h2 ↦ (hedge_not_xn j (h2 ▸ hax)).elim)
  · intro b hby hbω
    obtain ⟨γ, hγ, hγb⟩ := Ordinal.mem_toZFSet_iff.mp hby
    have hω_le_γ : Ordinal.omega0.{u} ≤ γ := by_contra fun hlt ↦
      hbω (by
        dsimp only; rw [← hγb, omega_eq_toZFSet_omega0]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_not_ge hlt))
    have hsub_lt : γ - Ordinal.omega0.{u} < (n : Ordinal.{u}) :=
      (add_lt_add_iff_left Ordinal.omega0.{u}).mp (by rwa [Ordinal.add_sub_cancel_of_le hω_le_γ])
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (hsub_lt.trans (Ordinal.natCast_lt_omega0 n))
    have hkn : k < n := Nat.cast_lt.mp (hk ▸ hsub_lt)
    have hγ_eq : Ordinal.omega0.{u} + (k : Ordinal.{u}) = γ := by
      rw [← hk, Ordinal.add_sub_cancel_of_le hω_le_γ]
    refine ⟨⟨edge ⟨k, hkn⟩, htransM.mem_trans (mem_range.mpr ⟨⟨k, hkn⟩, rfl⟩) hf_mem⟩,
      ⟨mem_range.mpr ⟨⟨k, hkn⟩, rfl⟩, by rw [← hγb, ← hγ_eq]; exact mem_pair.mpr (Or.inr rfl)⟩,
      fun e' he'f hbe' ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_range.mp he'f
    apply Subtype.ext
    rw [← hj] at hbe' ⊢
    exact (mem_pair.mp hbe').elim
      (fun h1 ↦ (hbω (h1 ▸ mem_omega_iff.mpr ⟨j.val, rfl⟩)).elim)
      (fun h2 ↦ congrArg edge (Fin.ext (Nat.cast_injective
        ((add_right_inj Ordinal.omega0.{u}).mp
          (Ordinal.toZFSet_injective
            (h2.symm.trans (hγb.symm.trans (congrArg Ordinal.toZFSet hγ_eq.symm))))))))
  · intro e hef
    obtain ⟨k, hk⟩ := mem_range.mp hef
    have ha_mem : (k.val : Ordinal.{u}).toZFSet ∈ xn :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr k.isLt)
    have hb_mem : (Ordinal.omega0.{u} + (k.val : Ordinal.{u})).toZFSet ∈ yn :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((add_lt_add_iff_left Ordinal.omega0.{u}).mpr (Nat.cast_lt.mpr k.isLt))
    refine ⟨⟨⟨(k.val : Ordinal.{u}).toZFSet, htransM.mem_trans ha_mem hxnM⟩,
        ⟨ha_mem, hk ▸ mem_pair.mpr (Or.inl rfl)⟩, fun a' ha'x ha'e ↦ ?_⟩,
      ⟨⟨(Ordinal.omega0.{u} + (k.val : Ordinal.{u})).toZFSet, htransM.mem_trans hb_mem hynM⟩,
        ⟨⟨hb_mem, hedge_not_om k⟩, hk ▸ mem_pair.mpr (Or.inr rfl)⟩, fun b' _ hb'ω hb'e ↦ ?_⟩⟩
    · rw [← hk] at ha'e
      exact (mem_pair.mp ha'e).elim (fun h1 ↦ Subtype.ext h1)
        fun h2 ↦ (hedge_not_xn k (h2 ▸ ha'x)).elim
    · rw [← hk] at hb'e
      exact (mem_pair.mp hb'e).elim
        (fun h1 ↦ (hb'ω (h1 ▸ mem_omega_iff.mpr ⟨k.val, rfl⟩)).elim) (fun h2 ↦ Subtype.ext h2)

/-- **Failure of First-Order Replacement in $V_{\omega + \omega}$**: the stage
`V_ (Ordinal.omega0 + Ordinal.omega0)` does not satisfy the first-order Replacement schema. -/
theorem not_satisfiesZFCAxiom_vonNeumann_omega0_add_omega0_replacement :
    ¬ SatisfiesZFCAxiom (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})) .replacement := by
  intro hrep
  let ωSub : (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})).toSubstructure :=
    ⟨ZFSet.omega.{u}, omega_mem_vonNeumann_omega0_add_omega0⟩
  have hfunc : ∀ x : (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})).toSubstructure,
      x.val ∈ ωSub.val →
      ∀ y₁ y₂ : (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})).toSubstructure,
        omegaAddMatchingFormula.Realize (Fin.cons x (Fin.cons y₁ ![ωSub])) →
        omegaAddMatchingFormula.Realize (Fin.cons x (Fin.cons y₂ ![ωSub])) → y₁ = y₂ := by
    intro x hxω y₁ y₂ h1 h2
    obtain ⟨n, hnx⟩ := mem_omega_iff.mp hxω
    have hx_eq : x = ⟨(n : Ordinal.{u}).toZFSet,
        (isTransitive_vonNeumann _).mem_trans
          (mem_omega_iff.mpr ⟨n, rfl⟩) omega_mem_vonNeumann_omega0_add_omega0⟩ :=
      Subtype.ext hnx.symm
    subst hx_eq
    exact Subtype.ext ((omegaAddMatching_unique h1).trans (omegaAddMatching_unique h2).symm)
  obtain ⟨b, hb⟩ := hrep 1 omegaAddMatchingFormula ωSub ![ωSub] hfunc
  have hmem_b : ∀ n : ℕ, (Ordinal.omega0.{u} + (n : Ordinal.{u})).toZFSet ∈ b.val := fun n ↦
    (hb ⟨(Ordinal.omega0.{u} + (n : Ordinal.{u})).toZFSet, toZFSet_omega0_add_nat_mem n⟩).mpr
      ⟨⟨(n : Ordinal.{u}).toZFSet,
        (isTransitive_vonNeumann _).mem_trans
          (mem_omega_iff.mpr ⟨n, rfl⟩) omega_mem_vonNeumann_omega0_add_omega0⟩,
        mem_omega_iff.mpr ⟨n, rfl⟩, omegaAddMatching_exists n⟩
  have hle : Ordinal.omega0.{u} + Ordinal.omega0.{u} ≤ b.val.rank := by
    have hlt_all : ∀ n : ℕ, Ordinal.omega0.{u} + (n : Ordinal.{u}) < b.val.rank := fun n ↦ by
      have h := rank_lt_of_mem (hmem_b n)
      rwa [Ordinal.rank_toZFSet] at h
    by_contra hlt
    push Not at hlt
    have hω_le : Ordinal.omega0.{u} ≤ b.val.rank := le_self_add.trans (hlt_all 0).le
    have hsub_lt : b.val.rank - Ordinal.omega0.{u} < Ordinal.omega0.{u} :=
      (add_lt_add_iff_left Ordinal.omega0.{u}).mp (by rwa [Ordinal.add_sub_cancel_of_le hω_le])
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub_lt
    have heq : b.val.rank = Ordinal.omega0.{u} + (n : Ordinal.{u}) := by
      rw [← hn, Ordinal.add_sub_cancel_of_le hω_le]
    exact (lt_irrefl b.val.rank) (heq ▸ hlt_all n)
  exact (not_lt_of_ge hle) (mem_vonNeumann.mp b.property)

/-- **Complete ZFC Axiom Classification of $V_{\omega + \omega}$**: `V_ (ω + ω)` satisfies a
$\mathrm{ZFC}$ axiom if and only if it is not Replacement. -/
theorem satisfiesZFCAxiom_vonNeumann_omega0_add_omega0_iff (ax : ZFCAxiom) :
    SatisfiesZFCAxiom (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})) ax ↔ ax ≠ .replacement := by
  constructor
  · rintro h rfl
    exact not_satisfiesZFCAxiom_vonNeumann_omega0_add_omega0_replacement h
  · exact satisfiesZFCAxiom_vonNeumann_of_omega0_lt_isSuccLimit isSuccLimit_omega0_add_omega0
      (lt_add_of_pos_right Ordinal.omega0.{u} Ordinal.omega0_pos) ax

/-- `V_ (ω + ω)` is a canonical transitive model of $\mathrm{ZC}$ that fails $\mathrm{ZFC}$. -/
theorem satisfiesZC_and_not_satisfiesZFC_vonNeumann_omega0_add_omega0 :
    SatisfiesZC (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})) ∧
      ¬ SatisfiesZFC (V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})) :=
  ⟨satisfiesZC_vonNeumann_of_omega0_lt_isSuccLimit isSuccLimit_omega0_add_omega0
      (lt_add_of_pos_right Ordinal.omega0.{u} Ordinal.omega0_pos),
    fun h ↦ not_satisfiesZFCAxiom_vonNeumann_omega0_add_omega0_replacement (h .replacement)⟩

end ReplacementFailure

/-! ### Sharpness at successor stages and non-tautology witnesses -/

section SharpnessWitnesses

/-- Every successor stage `V_ (α + 1)` fails the Axiom of Powerset. -/
theorem not_satisfiesZFCAxiom_vonNeumann_succ_powerset (α : Ordinal.{u}) :
    ¬ SatisfiesZFCAxiom (V_ (α + 1)) .powerset := by
  intro hpow
  have hV_mem : V_ α ∈ V_ (α + 1) :=
    vonNeumann_mem_of_lt (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ α)
  obtain ⟨p, hpM, hp⟩ := hpow (V_ α) hV_mem
  have hlt1 : α < p.rank := by
    have h := rank_lt_of_mem ((hp (V_ α) hV_mem).mpr fun _ _ h ↦ h)
    rwa [rank_vonNeumann] at h
  have hlt2 : p.rank < Order.succ α := by
    rw [Order.succ_eq_add_one]
    exact mem_vonNeumann.mp hpM
  exact not_lt_of_ge (Order.succ_le_of_lt hlt1) hlt2

/-- `V_ 1 = {∅}` fails Pairing (and hence fails $\mathrm{Z}$). -/
theorem not_satisfiesZFCAxiom_vonNeumann_one_pairing :
    ¬ SatisfiesZFCAxiom (V_ (1 : Ordinal.{u})) .pairing := by
  intro hpair
  have h0 : (∅ : ZFSet.{u}) ∈ V_ (1 : Ordinal.{u}) := by
    rw [mem_vonNeumann, rank_empty]
    exact zero_lt_one
  obtain ⟨p, hpM, hp⟩ := hpair ∅ h0 ∅ h0
  have hlt1 : (0 : Ordinal.{u}) < p.rank := rank_empty ▸ rank_lt_of_mem ((hp ∅ h0).mpr (Or.inl rfl))
  have hlt2 : p.rank < Order.succ (0 : Ordinal.{u}) := by
    simpa [Order.succ_eq_add_one] using mem_vonNeumann.mp hpM
  exact not_lt_of_ge (Order.succ_le_of_lt hlt1) hlt2

/-- Non-vacuity and non-tautology witness on `ZFSet.{u + 1}`: there exists a stage satisfying all
of $\mathrm{ZFC}$ (`V_ Ordinal.univ`) and a stage satisfying $\mathrm{ZC}$ while failing
$\mathrm{ZFC}$ (`V_ (ω + ω)`). -/
theorem exists_satisfiesZFC_and_exists_not :
    (∃ M : ZFSet.{u + 1}, SatisfiesZFC M) ∧
      (∃ M : ZFSet.{u + 1}, SatisfiesZC M ∧ ¬ SatisfiesZFC M) :=
  ⟨⟨V_ Ordinal.univ.{u, u + 1}, satisfiesZFC_vonNeumann_univ⟩,
    ⟨V_ (Ordinal.omega0.{u + 1} + Ordinal.omega0.{u + 1}),
      satisfiesZC_and_not_satisfiesZFC_vonNeumann_omega0_add_omega0⟩⟩

end SharpnessWitnesses

end ZFSet
