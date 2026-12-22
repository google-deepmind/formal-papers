module

public import PaperLib.Order.FixedPoint.ApproximationFixpoint.Defs
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Supported, Kripke–Kleene, Stable, and Well-Founded Fixpoints in AFT

This module completes the core machinery of Denecker–Marek–Truszczyński **Approximation Fixpoint
Theory (AFT)** on the consistent approximation space `PaperLib.Order.ConsistentPair L` over a
complete lattice `L`:

1. **Supported and Kripke–Kleene Fixpoints (`PaperLib.Order.IsSupportedFixpoint`,
   `PaperLib.Order.kripkeKleeneFixpoint`)**:
   - Every $\le_p$-monotone operator $A : L^c \to_o L^c$ admits a $\le_p$-least fixpoint (and
     $\le_p$-least pre-fixpoint) `PaperLib.Order.kripkeKleeneFixpoint A` via
     `PaperLib.Order.cpoLfp`.
2. **Stable Fixpoints and Exact Criterion (`PaperLib.Order.IsStableFixpoint`)**:
   - A consistent pair $\langle x, y \rangle \in L^c$ is a stable fixpoint of $A$ when
     $A\langle x, y \rangle = \langle x, y \rangle$ and $x, y$ are respectively the least
     pre-fixpoints of $A_1(\cdot, y)$ on $[\bot, y]$ and $A_2(x, \cdot)$ on $[x, \top]$.
   - Interval invariance (`PaperLib.Order.lowerEval_le_of_le_map`,
     `PaperLib.Order.le_upperEval_of_le_map`), bundled `OrderHom.lfp` characterization
     (`PaperLib.Order.isStableFixpoint_iff_lfp`), and exact stable fixpoint characterization
     (`PaperLib.Order.isStableFixpoint_exact_iff`).
3. **Well-Founded Fixpoint (`PaperLib.Order.wellFoundedFixpoint`)**:
   - Every exact approximator $A : L^c \to_o L^c$ on a complete lattice admits a unique
     $\le_p$-least stable fixpoint `PaperLib.Order.wellFoundedFixpoint A hA`
     (`PaperLib.Order.isLeast_isStableFixpoint_wellFoundedFixpoint`), above the Kripke–Kleene
     fixpoint (`PaperLib.Order.kripkeKleeneFixpoint_le_wellFoundedFixpoint`), constructed via
     Bourbaki–Witt under standard Lean axioms.
4. **Separating Finite Witnesses**:
   - Concrete finite operators on `Bool` and `Fin 2 → Bool` separating the Kripke–Kleene,
     well-founded, and two-valued exact stable fixpoint semantics.

## Main declarations

- `PaperLib.Order.IsSupportedFixpoint`, `PaperLib.Order.kripkeKleeneFixpoint`,
  `PaperLib.Order.map_kripkeKleeneFixpoint`, `PaperLib.Order.kripkeKleeneFixpoint_le`,
  `PaperLib.Order.isLeast_isSupportedFixpoint_kripkeKleeneFixpoint`,
  `PaperLib.Order.isLeast_kripkeKleeneFixpoint_le`: supported and Kripke–Kleene fixpoints.
- `PaperLib.Order.IsStableFixpoint`, `PaperLib.Order.lowerStableRevision`,
  `PaperLib.Order.upperStableRevision`, `PaperLib.Order.lowerIntervalOp`,
  `PaperLib.Order.upperIntervalOp`, `PaperLib.Order.lowerEval_le_of_le_map`,
  `PaperLib.Order.le_upperEval_of_le_map`, `PaperLib.Order.isStableFixpoint_iff_revisions`,
  `PaperLib.Order.isStableFixpoint_iff_lfp`, `PaperLib.Order.isStableFixpoint_exact_iff`: stable
  fixpoints and their `OrderHom.lfp` and exact characterizations.
- `PaperLib.Order.wellFoundedFixpoint`, `PaperLib.Order.isStableFixpoint_wellFoundedFixpoint`,
  `PaperLib.Order.wellFoundedFixpoint_le`,
  `PaperLib.Order.isLeast_isStableFixpoint_wellFoundedFixpoint`,
  `PaperLib.Order.kripkeKleeneFixpoint_le_wellFoundedFixpoint`: existence and leastness of the
  well-founded fixpoint.
- `PaperLib.Order.idApproxBool`, `PaperLib.Order.kripkeKleene_lt_wellFounded_id`,
  `PaperLib.Order.notApproxBool`, `PaperLib.Order.wellFounded_eq_bot_not`,
  `PaperLib.Order.coupledNotApprox`,
  `PaperLib.Order.exists_two_exact_stableFixpoints_coupledNot`: finite separating witnesses.

## References

- M. Denecker, V. W. Marek, M. Truszczyński, *Ultimate approximations in nonmonotonic knowledge
  representation systems*, 2002 (arXiv:cs/0205014, DOI: 10.48550/arxiv.cs/0205014).
- A. Charalambidis, P. Rondogiannis, I. Symeonidou, *Approximation Fixpoint Theory and the
  Well-Founded Semantics of Higher-Order Logic Programs*, Theory and Practice of Logic Programming,
  2018 (DOI: 10.1017/s1471068418000108).
- B. A. Davey, H. A. Priestley, *Introduction to Lattices and Order*, Cambridge University Press,
  2002 (DOI: 10.1017/cbo9780511809088).
* Samuele Pollaci, *Fixpoint Semantics for DatalogMTL with Negation*, arXiv:2601.03841 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

section SupportedAndKripkeKleene

variable {L : Type*}

/-- A consistent pair $p \in L^c$ is a **supported fixpoint** of $A : L^c \to_o L^c$ if
$A(p) = p$. -/
@[expose]
def IsSupportedFixpoint [Preorder L] (A : ConsistentPair L →o ConsistentPair L)
    (p : ConsistentPair L) : Prop :=
  A p = p

/-- Unfolding characterization of `PaperLib.Order.IsSupportedFixpoint`. -/
@[simp, grind =]
lemma isSupportedFixpoint_iff [Preorder L] (A : ConsistentPair L →o ConsistentPair L)
    (p : ConsistentPair L) : IsSupportedFixpoint A p ↔ A p = p :=
  Iff.rfl

variable [CompleteLattice L]

/-- The **Kripke–Kleene fixpoint** of a monotone operator $A : L^c \to_o L^c$ on the consistent
approximation space of a complete lattice $L$. -/
@[expose]
noncomputable def kripkeKleeneFixpoint (A : ConsistentPair L →o ConsistentPair L) :
    ConsistentPair L :=
  cpoLfp A

/-- Definitional formula for `PaperLib.Order.kripkeKleeneFixpoint`. -/
lemma kripkeKleeneFixpoint_def (A : ConsistentPair L →o ConsistentPair L) :
    kripkeKleeneFixpoint A = cpoLfp A :=
  rfl

/-- `PaperLib.Order.kripkeKleeneFixpoint A` is a fixpoint of `A`. -/
@[simp]
theorem map_kripkeKleeneFixpoint (A : ConsistentPair L →o ConsistentPair L) :
    A (kripkeKleeneFixpoint A) = kripkeKleeneFixpoint A :=
  map_cpoLfp A

/-- `PaperLib.Order.kripkeKleeneFixpoint A` is a supported fixpoint of `A`. -/
theorem isSupportedFixpoint_kripkeKleeneFixpoint (A : ConsistentPair L →o ConsistentPair L) :
    IsSupportedFixpoint A (kripkeKleeneFixpoint A) :=
  map_kripkeKleeneFixpoint A

/-- Every pre-fixpoint of `A` lies above `PaperLib.Order.kripkeKleeneFixpoint A`. -/
theorem kripkeKleeneFixpoint_le (A : ConsistentPair L →o ConsistentPair L) {p : ConsistentPair L}
    (hp : A p ≤ p) : kripkeKleeneFixpoint A ≤ p :=
  cpoLfp_le A hp

/-- Every fixpoint of `A` lies above `PaperLib.Order.kripkeKleeneFixpoint A`. -/
theorem kripkeKleeneFixpoint_le_fixed (A : ConsistentPair L →o ConsistentPair L)
    {p : ConsistentPair L} (hp : A p = p) : kripkeKleeneFixpoint A ≤ p :=
  cpoLfp_le_fixed A hp

/-- `PaperLib.Order.kripkeKleeneFixpoint A` is the $\le_p$-least supported fixpoint of `A`. -/
theorem isLeast_isSupportedFixpoint_kripkeKleeneFixpoint
    (A : ConsistentPair L →o ConsistentPair L) :
    IsLeast { p : ConsistentPair L | IsSupportedFixpoint A p } (kripkeKleeneFixpoint A) :=
  isLeast_cpoLfp A

/-- `PaperLib.Order.kripkeKleeneFixpoint A` is the $\le_p$-least pre-fixpoint of `A`. -/
theorem isLeast_kripkeKleeneFixpoint_le (A : ConsistentPair L →o ConsistentPair L) :
    IsLeast { p : ConsistentPair L | A p ≤ p } (kripkeKleeneFixpoint A) :=
  isLeast_cpoLfp_le A

end SupportedAndKripkeKleene

section StableFixpoints

variable {L : Type*} [CompleteLattice L]

private lemma fst_eq_lowerEval (A : ConsistentPair L →o ConsistentPair L) (p : ConsistentPair L) :
    (A p).fst = ConsistentPair.lowerEval A p.fst p.snd p.le_coord := by
  rw [ConsistentPair.lowerEval_def]
  exact congrArg (fun q ↦ (A q).fst) (ConsistentPair.ext (by simp) (by simp))

private lemma snd_eq_upperEval (A : ConsistentPair L →o ConsistentPair L) (p : ConsistentPair L) :
    (A p).snd = ConsistentPair.upperEval A p.fst p.snd p.le_coord := by
  rw [ConsistentPair.upperEval_def]
  exact congrArg (fun q ↦ (A q).snd) (ConsistentPair.ext (by simp) (by simp))

private lemma lowerEval_eq_upperEval_of_exact {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) (x : L) :
    ConsistentPair.lowerEval A x x le_rfl = ConsistentPair.upperEval A x x le_rfl := by
  rw [ConsistentPair.lowerEval_def, ConsistentPair.upperEval_def]
  have hmk : ConsistentPair.mk' x x le_rfl = ConsistentPair.exact x :=
    ConsistentPair.ext (by simp) (by simp)
  rw [hmk]
  exact (isExactApproximator_iff A).mp hA x

/-- A consistent pair $p = \langle x, y \rangle \in L^c$ is a **stable fixpoint** of $A$ if
$A(p) = p$, $x$ is a lower bound of all pre-fixpoints $z \le y$ of $A_1(\cdot, y)$, and $y$ is a
lower bound of all pre-fixpoints $w \ge x$ of $A_2(x, \cdot)$. -/
@[expose]
def IsStableFixpoint (A : ConsistentPair L →o ConsistentPair L) (p : ConsistentPair L) : Prop :=
  A p = p ∧
    (∀ z : L, ∀ h : z ≤ p.snd, ConsistentPair.lowerEval A z p.snd h ≤ z → p.fst ≤ z) ∧
    (∀ w : L, ∀ h : p.fst ≤ w, ConsistentPair.upperEval A p.fst w h ≤ w → p.snd ≤ w)

/-- Unfolding characterization of `PaperLib.Order.IsStableFixpoint`. -/
@[grind =]
lemma isStableFixpoint_iff (A : ConsistentPair L →o ConsistentPair L) (p : ConsistentPair L) :
    IsStableFixpoint A p ↔
      A p = p ∧
        (∀ z : L, ∀ h : z ≤ p.snd, ConsistentPair.lowerEval A z p.snd h ≤ z → p.fst ≤ z) ∧
        (∀ w : L, ∀ h : p.fst ≤ w, ConsistentPair.upperEval A p.fst w h ≤ w → p.snd ≤ w) :=
  Iff.rfl

/-- Every stable fixpoint is a supported fixpoint. -/
lemma IsStableFixpoint.isSupportedFixpoint {A : ConsistentPair L →o ConsistentPair L}
    {p : ConsistentPair L} (hp : IsStableFixpoint A p) : IsSupportedFixpoint A p :=
  hp.1

/-- Lower stable revision operator
$C_A^\downarrow(y) = \bigwedge \{ z \le y \mid A_1(z, y) \le z \}$. -/
@[expose]
noncomputable def lowerStableRevision (A : ConsistentPair L →o ConsistentPair L) (y : L) : L :=
  sInf { z : L | ∃ h : z ≤ y, ConsistentPair.lowerEval A z y h ≤ z }

/-- Upper stable revision operator
$C_A^\uparrow(x) = \bigwedge \{ w \ge x \mid A_2(x, w) \le w \}$. -/
@[expose]
noncomputable def upperStableRevision (A : ConsistentPair L →o ConsistentPair L) (x : L) : L :=
  sInf { w : L | ∃ h : x ≤ w, ConsistentPair.upperEval A x w h ≤ w }

/-- Definitional formula for `PaperLib.Order.lowerStableRevision`. -/
lemma lowerStableRevision_def (A : ConsistentPair L →o ConsistentPair L) (y : L) :
    lowerStableRevision A y =
      sInf { z : L | ∃ h : z ≤ y, ConsistentPair.lowerEval A z y h ≤ z } :=
  rfl

/-- Definitional formula for `PaperLib.Order.upperStableRevision`. -/
lemma upperStableRevision_def (A : ConsistentPair L →o ConsistentPair L) (x : L) :
    upperStableRevision A x =
      sInf { w : L | ∃ h : x ≤ w, ConsistentPair.upperEval A x w h ≤ w } :=
  rfl

/-- Interval invariance for the lower coordinate of an exact approximator on a reliable pair:
if $A$ is exact and $p \le_p A(p)$, then $A_1(z, p.\mathrm{snd}) \le p.\mathrm{snd}$ for every
$z \le p.\mathrm{snd}$. -/
theorem lowerEval_le_of_le_map {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) {p : ConsistentPair L} (hp : p ≤ A p) {z : L}
    (hz : z ≤ p.snd) :
    ConsistentPair.lowerEval A z p.snd hz ≤ p.snd := by
  have h1 : ConsistentPair.lowerEval A z p.snd hz ≤
      ConsistentPair.lowerEval A p.snd p.snd le_rfl :=
    ConsistentPair.lowerEval_mono_anti A hz le_rfl hz le_rfl
  have h2 := lowerEval_eq_upperEval_of_exact hA p.snd
  have h3 : ConsistentPair.upperEval A p.snd p.snd le_rfl ≤
      ConsistentPair.upperEval A p.fst p.snd p.le_coord :=
    ConsistentPair.upperEval_anti_mono A p.le_coord le_rfl p.le_coord le_rfl
  have h4 : ConsistentPair.upperEval A p.fst p.snd p.le_coord ≤ p.snd := by
    rw [← snd_eq_upperEval]
    exact (ConsistentPair.le_iff.mp hp).2
  exact h1.trans (h2.le.trans (h3.trans h4))

/-- Interval invariance for the upper coordinate of an exact approximator on a reliable pair:
if $A$ is exact and $p \le_p A(p)$, then $p.\mathrm{fst} \le A_2(p.\mathrm{fst}, w)$ for every
$w \ge p.\mathrm{fst}$. -/
theorem le_upperEval_of_le_map {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) {p : ConsistentPair L} (hp : p ≤ A p) {w : L}
    (hw : p.fst ≤ w) :
    p.fst ≤ ConsistentPair.upperEval A p.fst w hw := by
  have h1 : p.fst ≤ ConsistentPair.lowerEval A p.fst p.snd p.le_coord := by
    rw [← fst_eq_lowerEval]
    exact (ConsistentPair.le_iff.mp hp).1
  have h2 : ConsistentPair.lowerEval A p.fst p.snd p.le_coord ≤
      ConsistentPair.lowerEval A p.fst p.fst le_rfl :=
    ConsistentPair.lowerEval_mono_anti A le_rfl p.le_coord p.le_coord le_rfl
  have h3 := lowerEval_eq_upperEval_of_exact hA p.fst
  have h4 : ConsistentPair.upperEval A p.fst p.fst le_rfl ≤
      ConsistentPair.upperEval A p.fst w hw :=
    ConsistentPair.upperEval_anti_mono A le_rfl hw hw le_rfl
  exact h1.trans (h2.trans (h3.le.trans h4))

/-- Bundled monotone self-map $z \mapsto A_1(z, y)$ on `Set.Iic y` (`[\bot, y]`). -/
@[expose] def lowerIntervalOp (A : ConsistentPair L →o ConsistentPair L) (y : L)
    (hy : ∀ z : L, ∀ h : z ≤ y, ConsistentPair.lowerEval A z y h ≤ y) :
    Set.Iic y →o Set.Iic y where
  toFun z := ⟨ConsistentPair.lowerEval A z.val y z.property, hy z.val z.property⟩
  monotone' z₁ z₂ hz := ConsistentPair.lowerEval_mono_anti A hz le_rfl z₁.property z₂.property

/-- Bundled monotone self-map $w \mapsto A_2(x, w)$ on `Set.Icc x ⊤` (`[x, \top]`). -/
@[expose] def upperIntervalOp (A : ConsistentPair L →o ConsistentPair L) (x : L)
    (hx : ∀ w : L, ∀ h : x ≤ w, x ≤ ConsistentPair.upperEval A x w h) :
    Set.Icc x (⊤ : L) →o Set.Icc x (⊤ : L) where
  toFun w := ⟨ConsistentPair.upperEval A x w.val w.property.1, hx w.val w.property.1, le_top⟩
  monotone' w₁ w₂ hw := ConsistentPair.upperEval_anti_mono A le_rfl hw w₂.property.1 w₁.property.1

/-- Evaluation of `PaperLib.Order.lowerIntervalOp`. -/
@[simp]
lemma lowerIntervalOp_coe (A : ConsistentPair L →o ConsistentPair L) (y : L)
    (hy : ∀ z : L, ∀ h : z ≤ y, ConsistentPair.lowerEval A z y h ≤ y) (z : Set.Iic y) :
    (lowerIntervalOp A y hy z : L) = ConsistentPair.lowerEval A z.val y z.property :=
  rfl

/-- Evaluation of `PaperLib.Order.upperIntervalOp`. -/
@[simp]
lemma upperIntervalOp_coe (A : ConsistentPair L →o ConsistentPair L) (x : L)
    (hx : ∀ w : L, ∀ h : x ≤ w, x ≤ ConsistentPair.upperEval A x w h)
    (w : Set.Icc x (⊤ : L)) :
    (upperIntervalOp A x hx w : L) = ConsistentPair.upperEval A x w.val w.property.1 :=
  rfl

/-- The Knaster–Tarski least fixpoint of `PaperLib.Order.lowerIntervalOp` on `Set.Iic y` coincides
with `PaperLib.Order.lowerStableRevision A y`. -/
theorem lfp_lowerIntervalOp_eq (A : ConsistentPair L →o ConsistentPair L) (y : L)
    (hy : ∀ z : L, ∀ h : z ≤ y, ConsistentPair.lowerEval A z y h ≤ y) :
    (OrderHom.lfp (lowerIntervalOp A y hy)).val = lowerStableRevision A y := by
  let f := lowerIntervalOp A y hy
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro z ⟨hz, hpre⟩
    exact OrderHom.lfp_le f (a := ⟨z, hz⟩) hpre
  · refine sInf_le ⟨(OrderHom.lfp f).property, ?_⟩
    have hfix : f (OrderHom.lfp f) = OrderHom.lfp f := OrderHom.map_lfp f
    exact (congrArg Subtype.val hfix).le

/-- The Knaster–Tarski least fixpoint of `PaperLib.Order.upperIntervalOp` on `Set.Icc x ⊤` coincides
with `PaperLib.Order.upperStableRevision A x`. -/
theorem lfp_upperIntervalOp_eq (A : ConsistentPair L →o ConsistentPair L) (x : L)
    (hx : ∀ w : L, ∀ h : x ≤ w, x ≤ ConsistentPair.upperEval A x w h) :
    (@OrderHom.lfp (Set.Icc x (⊤ : L))
      (@Set.Icc.completeLattice L _ x ⊤ ⟨le_top⟩) (upperIntervalOp A x hx)).val =
      upperStableRevision A x := by
  let instCC := @Set.Icc.completeLattice L _ x ⊤ ⟨le_top⟩
  let g := upperIntervalOp A x hx
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro w ⟨hw, hpre⟩
    exact @OrderHom.lfp_le (Set.Icc x (⊤ : L)) instCC g ⟨w, hw, le_top⟩ hpre
  · refine sInf_le ⟨(@OrderHom.lfp (Set.Icc x (⊤ : L)) instCC g).property.1, ?_⟩
    have hfix : g (@OrderHom.lfp (Set.Icc x (⊤ : L)) instCC g) =
        @OrderHom.lfp (Set.Icc x (⊤ : L)) instCC g :=
      @OrderHom.map_lfp (Set.Icc x (⊤ : L)) instCC g
    exact (congrArg Subtype.val hfix).le

/-- Characterization of `PaperLib.Order.IsStableFixpoint` in terms of
`PaperLib.Order.lowerStableRevision` and `PaperLib.Order.upperStableRevision`. -/
theorem isStableFixpoint_iff_revisions (A : ConsistentPair L →o ConsistentPair L)
    (p : ConsistentPair L) :
    IsStableFixpoint A p ↔
      A p = p ∧ p.fst = lowerStableRevision A p.snd ∧ p.snd = upperStableRevision A p.fst := by
  constructor
  · rintro ⟨hfix, hlo, hhi⟩
    have hlo_mem :
        p.fst ∈ { z : L | ∃ h : z ≤ p.snd, ConsistentPair.lowerEval A z p.snd h ≤ z } :=
      ⟨p.le_coord, by rw [← fst_eq_lowerEval, hfix]⟩
    have hhi_mem :
        p.snd ∈ { w : L | ∃ h : p.fst ≤ w, ConsistentPair.upperEval A p.fst w h ≤ w } :=
      ⟨p.le_coord, by rw [← snd_eq_upperEval, hfix]⟩
    refine ⟨hfix, le_antisymm (le_sInf ?_) (sInf_le hlo_mem),
      le_antisymm (le_sInf ?_) (sInf_le hhi_mem)⟩
    · rintro z ⟨hz, hpre⟩
      exact hlo z hz hpre
    · rintro w ⟨hw, hpre⟩
      exact hhi w hw hpre
  · rintro ⟨hfix, hlo, hhi⟩
    refine ⟨hfix, fun z hz hpre ↦ ?_, fun w hw hpre ↦ ?_⟩
    · rw [hlo]
      exact sInf_le ⟨hz, hpre⟩
    · rw [hhi]
      exact sInf_le ⟨hw, hpre⟩

/-- Characterization of `PaperLib.Order.IsStableFixpoint` of an exact approximator in terms of
`OrderHom.lfp` on the intervals `[\bot, p.snd]` and `[p.fst, \top]`. -/
theorem isStableFixpoint_iff_lfp {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) (p : ConsistentPair L) :
    IsStableFixpoint A p ↔
      ∃ (hp : p ≤ A p),
        A p = p ∧
        p.fst = (OrderHom.lfp (lowerIntervalOp A p.snd
          (fun _ hz ↦ lowerEval_le_of_le_map hA hp hz))).val ∧
        p.snd = (@OrderHom.lfp (Set.Icc p.fst (⊤ : L))
          (@Set.Icc.completeLattice L _ p.fst ⊤ ⟨le_top⟩) (upperIntervalOp A p.fst
          (fun _ hw ↦ le_upperEval_of_le_map hA hp hw))).val := by
  constructor
  · intro hst
    have hp : p ≤ A p := hst.1.symm.le
    obtain ⟨hfix, hlo, hhi⟩ := (isStableFixpoint_iff_revisions A p).mp hst
    refine ⟨hp, hfix, ?_, ?_⟩
    · rw [lfp_lowerIntervalOp_eq]
      exact hlo
    · rw [lfp_upperIntervalOp_eq]
      exact hhi
  · rintro ⟨hp, hfix, hlo, hhi⟩
    rw [lfp_lowerIntervalOp_eq] at hlo
    rw [lfp_upperIntervalOp_eq] at hhi
    exact (isStableFixpoint_iff_revisions A p).mpr ⟨hfix, hlo, hhi⟩

/-- An exact pair `ConsistentPair.exact x` is a stable fixpoint of a consistent approximator `A`
of `O` if and only if `O x = x` and `x` is the least pre-fixpoint of `A_1(·, x)` on `[\bot, x]`. -/
theorem isStableFixpoint_exact_iff {A : ConsistentPair L →o ConsistentPair L} {O : L → L}
    (hA : IsConsistentApproximator A O) (x : L) :
    IsStableFixpoint A (ConsistentPair.exact x) ↔
      O x = x ∧ ∀ z : L, ∀ h : z ≤ x, ConsistentPair.lowerEval A z x h ≤ z → x ≤ z := by
  constructor
  · rintro ⟨hfix, hlo, _⟩
    refine ⟨?_, ?_⟩
    · have := congrArg ConsistentPair.fst hfix
      simpa [hA.fst_exact] using this
    · simpa using hlo
  · rintro ⟨hOx, hlo⟩
    refine ⟨?_, ?_, fun w hw _ ↦ ?_⟩
    · rw [(isConsistentApproximator_iff A O).mp hA x, hOx]
    · simpa using hlo
    · simpa using hw

/-- Revision-operator variant of `PaperLib.Order.isStableFixpoint_exact_iff`. -/
theorem isStableFixpoint_exact_iff_revision {A : ConsistentPair L →o ConsistentPair L} {O : L → L}
    (hA : IsConsistentApproximator A O) (x : L) :
    IsStableFixpoint A (ConsistentPair.exact x) ↔
      O x = x ∧ x = lowerStableRevision A x := by
  rw [isStableFixpoint_exact_iff hA x]
  refine and_congr_right fun hOx ↦ ?_
  have hx_mem : x ∈ { z : L | ∃ h : z ≤ x, ConsistentPair.lowerEval A z x h ≤ z } :=
    ⟨le_rfl, by simp [ConsistentPair.lowerEval_exact hA x, hOx]⟩
  exact ⟨fun h ↦ le_antisymm (le_sInf fun z ⟨hz, hpre⟩ ↦ h z hz hpre) (sInf_le hx_mem),
    fun hx z hz hpre ↦ by rw [hx]; exact sInf_le ⟨hz, hpre⟩⟩

end StableFixpoints

section WellFoundedFixpoint

variable {L : Type*} [CompleteLattice L]

private lemma lowerStableRevision_fixed_of_le_map {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) {p : ConsistentPair L} (hp : p ≤ A p) :
    lowerStableRevision A p.snd ≤ p.snd ∧
      ∃ h : lowerStableRevision A p.snd ≤ p.snd,
        ConsistentPair.lowerEval A (lowerStableRevision A p.snd) p.snd h =
          lowerStableRevision A p.snd := by
  let f := lowerIntervalOp A p.snd (fun _ hz ↦ lowerEval_le_of_le_map hA hp hz)
  have heq : (OrderHom.lfp f).val = lowerStableRevision A p.snd := lfp_lowerIntervalOp_eq A p.snd _
  have hle : lowerStableRevision A p.snd ≤ p.snd := heq ▸ (OrderHom.lfp f).property
  refine ⟨hle, hle, ?_⟩
  have hfix : (f (OrderHom.lfp f)).val = (OrderHom.lfp f).val :=
    congrArg Subtype.val (OrderHom.map_lfp f)
  rw [lowerIntervalOp_coe] at hfix
  have hmk : ConsistentPair.mk' (lowerStableRevision A p.snd) p.snd hle =
      ConsistentPair.mk' (OrderHom.lfp f).val p.snd (OrderHom.lfp f).property :=
    ConsistentPair.ext (by simp [heq]) (by simp)
  have hfix' : (A (ConsistentPair.mk' (OrderHom.lfp f).val p.snd (OrderHom.lfp f).property)).fst =
      (OrderHom.lfp f).val := by
    simpa [ConsistentPair.lowerEval_def] using hfix
  rw [ConsistentPair.lowerEval_def, hmk, hfix', heq]

private lemma upperStableRevision_fixed_of_le_map {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) {p : ConsistentPair L} (hp : p ≤ A p) :
    p.fst ≤ upperStableRevision A p.fst ∧ upperStableRevision A p.fst ≤ p.snd ∧
      ∃ h : p.fst ≤ upperStableRevision A p.fst,
        ConsistentPair.upperEval A p.fst (upperStableRevision A p.fst) h =
          upperStableRevision A p.fst := by
  let instCC := @Set.Icc.completeLattice L _ p.fst ⊤ ⟨le_top⟩
  let g := upperIntervalOp A p.fst (fun _ hw ↦ le_upperEval_of_le_map hA hp hw)
  have heq : (@OrderHom.lfp (Set.Icc p.fst (⊤ : L)) instCC g).val =
      upperStableRevision A p.fst :=
    lfp_upperIntervalOp_eq A p.fst _
  have hp_mem :
      p.snd ∈ { w : L | ∃ h : p.fst ≤ w, ConsistentPair.upperEval A p.fst w h ≤ w } := by
    refine ⟨p.le_coord, ?_⟩
    rw [← snd_eq_upperEval]
    exact (ConsistentPair.le_iff.mp hp).2
  have hge : p.fst ≤ upperStableRevision A p.fst :=
    heq ▸ (@OrderHom.lfp (Set.Icc p.fst (⊤ : L)) instCC g).property.1
  refine ⟨hge, sInf_le hp_mem, hge, ?_⟩
  have hfix : (g (@OrderHom.lfp (Set.Icc p.fst (⊤ : L)) instCC g)).val =
      (@OrderHom.lfp (Set.Icc p.fst (⊤ : L)) instCC g).val :=
    congrArg Subtype.val (@OrderHom.map_lfp (Set.Icc p.fst (⊤ : L)) instCC g)
  rw [upperIntervalOp_coe] at hfix
  have hmk : ConsistentPair.mk' p.fst (upperStableRevision A p.fst) hge =
      ConsistentPair.mk' p.fst (@OrderHom.lfp (Set.Icc p.fst (⊤ : L)) instCC g).val
        (@OrderHom.lfp (Set.Icc p.fst (⊤ : L)) instCC g).property.1 :=
    ConsistentPair.ext (by simp) (by simp [heq])
  rw [ConsistentPair.upperEval_def, hmk, ← ConsistentPair.upperEval_def, hfix, heq]

private lemma lowerStableRevision_anti {A : ConsistentPair L →o ConsistentPair L}
    {y₁ y₂ : L} (hy : y₁ ≤ y₂) :
    lowerStableRevision A y₂ ≤ lowerStableRevision A y₁ := by
  refine le_sInf ?_
  rintro z ⟨hz, hpre⟩
  refine sInf_le ⟨hz.trans hy, ?_⟩
  exact (ConsistentPair.lowerEval_mono_anti A le_rfl hy (hz.trans hy) hz).trans hpre

private def reliableSet (A : ConsistentPair L →o ConsistentPair L) : Set (ConsistentPair L) :=
  { p : ConsistentPair L |
      p ≤ A p ∧
      p.fst ≤ lowerStableRevision A p.snd ∧
      upperStableRevision A p.fst ≤ p.snd ∧
      ∀ q : ConsistentPair L, IsStableFixpoint A q → p ≤ q }

private lemma bot_mem_reliableSet (A : ConsistentPair L →o ConsistentPair L) :
    (⊥ : ConsistentPair L) ∈ reliableSet A :=
  ⟨bot_le, by simp, by simp, fun _ _ ↦ bot_le⟩

private lemma reliableStep_le {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) {p : ConsistentPair L} (hp : p ∈ reliableSet A) :
    lowerStableRevision A p.snd ≤ upperStableRevision A p.fst := by
  obtain ⟨hp_map, _, _, _⟩ := hp
  obtain ⟨hy'_ge, hy'_le, hy'_eq⟩ := upperStableRevision_fixed_of_le_map hA hp_map
  let y' := upperStableRevision A p.fst
  have h1 : ConsistentPair.lowerEval A y' p.snd hy'_le ≤
      ConsistentPair.lowerEval A y' y' le_rfl :=
    ConsistentPair.lowerEval_mono_anti A le_rfl hy'_le hy'_le le_rfl
  have h2 := lowerEval_eq_upperEval_of_exact hA y'
  have h3 : ConsistentPair.upperEval A y' y' le_rfl ≤
      ConsistentPair.upperEval A p.fst y' hy'_ge :=
    ConsistentPair.upperEval_anti_mono A hy'_ge le_rfl hy'_ge le_rfl
  have hpre : ConsistentPair.lowerEval A y' p.snd hy'_le ≤ y' :=
    h1.trans (h2.le.trans (h3.trans hy'_eq.choose_spec.le))
  exact sInf_le ⟨hy'_le, hpre⟩

private noncomputable def reliableRevision (A : ConsistentPair L →o ConsistentPair L)
    (hA : IsExactApproximator A) (p : { p : ConsistentPair L // p ∈ reliableSet A }) :
    ConsistentPair L :=
  ConsistentPair.mk' (lowerStableRevision A p.val.snd) (upperStableRevision A p.val.fst)
    (reliableStep_le hA p.property)

private lemma le_reliableRevision {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) (p : { p : ConsistentPair L // p ∈ reliableSet A }) :
    p.val ≤ reliableRevision A hA p := by
  rw [ConsistentPair.le_iff]
  simp only [reliableRevision, ConsistentPair.fst_mk', ConsistentPair.snd_mk']
  exact ⟨p.property.2.1, p.property.2.2.1⟩

private lemma reliableRevision_mem {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) (p : { p : ConsistentPair L // p ∈ reliableSet A }) :
    reliableRevision A hA p ∈ reliableSet A := by
  obtain ⟨hp_map, hx_le, _, h_all⟩ := p.property
  obtain ⟨_, hfx'⟩ := lowerStableRevision_fixed_of_le_map hA hp_map
  obtain ⟨hy'_ge, hy'_le, hfy'⟩ := upperStableRevision_fixed_of_le_map hA hp_map
  let x' := lowerStableRevision A p.val.snd
  let y' := upperStableRevision A p.val.fst
  let hxy' : x' ≤ y' := reliableStep_le hA p.property
  let p' := reliableRevision A hA p
  have hp'_fst : p'.fst = x' := ConsistentPair.fst_mk' x' y' hxy'
  have hp'_snd : p'.snd = y' := ConsistentPair.snd_mk' x' y' hxy'
  have hup_p' : ConsistentPair.upperEval A x' y' hxy' ≤ y' := by
    calc
      ConsistentPair.upperEval A x' y' hxy' ≤
          ConsistentPair.upperEval A p.val.fst y' hfy'.choose :=
        ConsistentPair.upperEval_anti_mono A hx_le le_rfl hfy'.choose hxy'
      _ = y' := hfy'.choose_spec
  have hp'_le_map : p' ≤ A p' := by
    rw [ConsistentPair.le_iff]
    refine ⟨?_, ?_⟩
    · rw [hp'_fst]
      have hlow_eq : (A p').fst = ConsistentPair.lowerEval A x' y' hxy' := by
        rw [ConsistentPair.lowerEval_def]
        rfl
      rw [hlow_eq]
      calc
        x' = ConsistentPair.lowerEval A x' p.val.snd hfx'.choose := hfx'.choose_spec.symm
        _ ≤ ConsistentPair.lowerEval A x' y' hxy' :=
          ConsistentPair.lowerEval_mono_anti A le_rfl hy'_le hfx'.choose hxy'
    · rw [hp'_snd]
      have hup_eq : (A p').snd = ConsistentPair.upperEval A x' y' hxy' := by
        rw [ConsistentPair.upperEval_def]
        rfl
      rw [hup_eq]
      exact hup_p'
  refine ⟨hp'_le_map, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [hp'_fst, hp'_snd]
    exact lowerStableRevision_anti hy'_le
  · rw [hp'_fst, hp'_snd]
    exact sInf_le ⟨hxy', hup_p'⟩
  · rw [ConsistentPair.le_iff, hp'_fst, hp'_snd]
    obtain ⟨hp_q1, hp_q2⟩ := ConsistentPair.le_iff.mp (h_all q hq)
    have hq_fix := hq.1
    have hq_lo := hq.2.1
    have hq_hi := hq.2.2
    have h_x'_u : x' ≤ q.fst := by
      refine sInf_le ⟨q.le_coord.trans hp_q2, ?_⟩
      calc
        ConsistentPair.lowerEval A q.fst p.val.snd (q.le_coord.trans hp_q2) ≤
            ConsistentPair.lowerEval A q.fst q.snd q.le_coord :=
          ConsistentPair.lowerEval_mono_anti A le_rfl hp_q2 (q.le_coord.trans hp_q2) q.le_coord
        _ = (A q).fst := (fst_eq_lowerEval A q).symm
        _ = q.fst := congrArg ConsistentPair.fst hq_fix
    have h_z_v : q.fst ≤ y' := by
      let z := y' ⊓ q.snd
      have hzv : z ≤ q.snd := inf_le_right
      have hzy' : z ≤ y' := inf_le_left
      have hxz : p.val.fst ≤ z := le_inf hy'_ge (hp_q1.trans q.le_coord)
      have hz_y' : ConsistentPair.lowerEval A z q.snd hzv ≤ y' := by
        have h1 := ConsistentPair.lowerEval_mono_anti A le_rfl hzv hzv le_rfl
        have h2 := lowerEval_eq_upperEval_of_exact hA z
        have h3 := ConsistentPair.upperEval_anti_mono A hxz hzy' hfy'.choose le_rfl
        exact h1.trans (h2.le.trans (h3.trans hfy'.choose_spec.le))
      have hz_v : ConsistentPair.lowerEval A z q.snd hzv ≤ q.snd := by
        have h1 := ConsistentPair.lowerEval_mono_anti A hzv le_rfl hzv le_rfl
        have h2 := lowerEval_eq_upperEval_of_exact hA q.snd
        have h3 := ConsistentPair.upperEval_anti_mono A q.le_coord le_rfl q.le_coord le_rfl
        have h4 : ConsistentPair.upperEval A q.fst q.snd q.le_coord ≤ q.snd := by
          rw [← snd_eq_upperEval, hq_fix]
        exact h1.trans (h2.le.trans (h3.trans h4))
      have hpre_z : ConsistentPair.lowerEval A z q.snd hzv ≤ z := le_inf hz_y' hz_v
      exact (hq_lo z hzv hpre_z).trans hzy'
    refine ⟨h_x'_u, hq_hi y' h_z_v ?_⟩
    calc
      ConsistentPair.upperEval A q.fst y' h_z_v ≤
          ConsistentPair.upperEval A p.val.fst y' hfy'.choose :=
        ConsistentPair.upperEval_anti_mono A hp_q1 le_rfl hfy'.choose h_z_v
      _ = y' := hfy'.choose_spec

private lemma reliableChain_isChain {A : ConsistentPair L →o ConsistentPair L}
    (c : NonemptyChain { p : ConsistentPair L // p ∈ reliableSet A }) :
    IsChain (· ≤ ·) ((_root_.Subtype.val : { p : ConsistentPair L // p ∈ reliableSet A } →
      ConsistentPair L) '' c.carrier) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
  exact c.isChain'.total hx hy

private def reliableChainLift {A : ConsistentPair L →o ConsistentPair L}
    (c : NonemptyChain { p : ConsistentPair L // p ∈ reliableSet A }) :
    NonemptyChain (ConsistentPair L) :=
  ⟨_root_.Subtype.val '' c.carrier, c.Nonempty'.image _, reliableChain_isChain c⟩

private lemma cSup_mem_reliableSet {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A)
    (c : NonemptyChain { p : ConsistentPair L // p ∈ reliableSet A }) :
    ChainCompletePartialOrder.cSup (reliableChainLift c) ∈ reliableSet A := by
  let c' := reliableChainLift c
  let s := ChainCompletePartialOrder.cSup c'
  have hs_map : s ≤ A s := by
    refine ChainCompletePartialOrder.cSup_le c' (A s) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact p.property.1.trans (A.mono (ChainCompletePartialOrder.le_cSup c' p.val ⟨p, hp, rfl⟩))
  have hy_le : lowerStableRevision A s.snd ≤ s.snd :=
    sInf_le ⟨le_rfl, lowerEval_le_of_le_map hA hs_map le_rfl⟩
  have hs_lo : s.fst ≤ lowerStableRevision A s.snd := by
    let u := ConsistentPair.mk' (lowerStableRevision A s.snd) s.snd hy_le
    have hsu : s ≤ u := by
      refine ChainCompletePartialOrder.cSup_le c' u ?_
      rintro _ ⟨p, hp, rfl⟩
      have hps : p.val ≤ s := ChainCompletePartialOrder.le_cSup c' p.val ⟨p, hp, rfl⟩
      rw [ConsistentPair.le_iff]
      simp only [u, ConsistentPair.fst_mk', ConsistentPair.snd_mk']
      exact ⟨p.property.2.1.trans (lowerStableRevision_anti (ConsistentPair.le_iff.mp hps).2),
        (ConsistentPair.le_iff.mp hps).2⟩
    simpa [u] using (ConsistentPair.le_iff.mp hsu).1
  refine ⟨hs_map, hs_lo, ?_, fun q hq ↦ ?_⟩
  · refine sInf_le ⟨s.le_coord, ?_⟩
    rw [← snd_eq_upperEval]
    exact (ConsistentPair.le_iff.mp hs_map).2
  · refine ChainCompletePartialOrder.cSup_le c' q ?_
    rintro _ ⟨p, hp, rfl⟩
    exact p.property.2.2.2 q hq

@[instance_reducible]
private noncomputable def reliableChainComplete {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) :
    ChainCompletePartialOrder { p : ConsistentPair L // p ∈ reliableSet A } where
  toPartialOrder := Subtype.partialOrder _
  cSup c := ⟨ChainCompletePartialOrder.cSup (reliableChainLift c), cSup_mem_reliableSet hA c⟩
  le_cSup c p hp := ChainCompletePartialOrder.le_cSup (reliableChainLift c) p.val ⟨p, hp, rfl⟩
  cSup_le c b h :=
    ChainCompletePartialOrder.cSup_le (reliableChainLift c) b.val fun _ ⟨p, hp, hEq⟩ ↦
      hEq ▸ h p hp

/-- Existence of a $\le_p$-least stable fixpoint for every exact approximator on a complete
lattice. -/
lemma exists_least_stableFixpoint {A : ConsistentPair L →o ConsistentPair L}
    (hA : IsExactApproximator A) :
    ∃ w : ConsistentPair L,
      IsStableFixpoint A w ∧ ∀ q : ConsistentPair L, IsStableFixpoint A q → w ≤ q := by
  let g : { p : ConsistentPair L // p ∈ reliableSet A } →
      { p : ConsistentPair L // p ∈ reliableSet A } :=
    fun p ↦ ⟨reliableRevision A hA p, reliableRevision_mem hA p⟩
  obtain ⟨w, hw⟩ := @ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary
    { p : ConsistentPair L // p ∈ reliableSet A } (reliableChainComplete hA) g
    ⟨⟨⊥, bot_mem_reliableSet A⟩⟩ fun p ↦ by
      change (p : ConsistentPair L) ≤ reliableRevision A hA p
      exact le_reliableRevision hA p
  have hw_eq : w.val = reliableRevision A hA w := (congrArg _root_.Subtype.val hw).symm
  have hw_fst : w.val.fst = lowerStableRevision A w.val.snd := by
    simpa [reliableRevision] using congrArg ConsistentPair.fst hw_eq
  have hw_snd : w.val.snd = upperStableRevision A w.val.fst := by
    simpa [reliableRevision] using congrArg ConsistentPair.snd hw_eq
  obtain ⟨hlo_le, hfx⟩ := lowerStableRevision_fixed_of_le_map hA w.property.1
  obtain ⟨hhi_ge, _, hfy⟩ := upperStableRevision_fixed_of_le_map hA w.property.1
  have hw_fix : A w.val = w.val := by
    refine ConsistentPair.ext ?_ ?_
    · rw [fst_eq_lowerEval]
      calc
        ConsistentPair.lowerEval A w.val.fst w.val.snd w.val.le_coord =
            ConsistentPair.lowerEval A (lowerStableRevision A w.val.snd) w.val.snd hlo_le := by
          rw [ConsistentPair.lowerEval_def, ConsistentPair.lowerEval_def]
          exact congrArg (fun q ↦ (A q).fst) (ConsistentPair.ext (by simp [hw_fst]) (by simp))
        _ = lowerStableRevision A w.val.snd := hfx.choose_spec
        _ = w.val.fst := hw_fst.symm
    · rw [snd_eq_upperEval]
      calc
        ConsistentPair.upperEval A w.val.fst w.val.snd w.val.le_coord =
            ConsistentPair.upperEval A w.val.fst (upperStableRevision A w.val.fst) hhi_ge := by
          rw [ConsistentPair.upperEval_def, ConsistentPair.upperEval_def]
          exact congrArg (fun q ↦ (A q).snd) (ConsistentPair.ext (by simp) (by simp [hw_snd]))
        _ = upperStableRevision A w.val.fst := hfy.choose_spec
        _ = w.val.snd := hw_snd.symm
  have hw_st : IsStableFixpoint A w.val :=
    (isStableFixpoint_iff_revisions A w.val).mpr ⟨hw_fix, hw_fst, hw_snd⟩
  exact ⟨w.val, hw_st, w.property.2.2.2⟩

/-- The **well-founded fixpoint** of an exact approximator $A : L^c \to_o L^c$ on a complete
lattice $L$: the unique $\le_p$-least stable fixpoint of $A$. -/
noncomputable def wellFoundedFixpoint (A : ConsistentPair L →o ConsistentPair L)
    (hA : IsExactApproximator A) : ConsistentPair L :=
  (exists_least_stableFixpoint hA).choose

/-- `PaperLib.Order.wellFoundedFixpoint A hA` is a stable fixpoint of `A`. -/
theorem isStableFixpoint_wellFoundedFixpoint (A : ConsistentPair L →o ConsistentPair L)
    (hA : IsExactApproximator A) :
    IsStableFixpoint A (wellFoundedFixpoint A hA) :=
  (exists_least_stableFixpoint hA).choose_spec.1

/-- `PaperLib.Order.wellFoundedFixpoint A hA` is a fixpoint of `A`. -/
@[simp]
theorem map_wellFoundedFixpoint (A : ConsistentPair L →o ConsistentPair L)
    (hA : IsExactApproximator A) :
    A (wellFoundedFixpoint A hA) = wellFoundedFixpoint A hA :=
  (isStableFixpoint_wellFoundedFixpoint A hA).1

/-- Every stable fixpoint of `A` lies above `PaperLib.Order.wellFoundedFixpoint A hA`. -/
theorem wellFoundedFixpoint_le (A : ConsistentPair L →o ConsistentPair L)
    (hA : IsExactApproximator A) {q : ConsistentPair L} (hq : IsStableFixpoint A q) :
    wellFoundedFixpoint A hA ≤ q :=
  (exists_least_stableFixpoint hA).choose_spec.2 q hq

/-- `PaperLib.Order.wellFoundedFixpoint A hA` is the $\le_p$-least stable fixpoint of `A`. -/
theorem isLeast_isStableFixpoint_wellFoundedFixpoint (A : ConsistentPair L →o ConsistentPair L)
    (hA : IsExactApproximator A) :
    IsLeast { q : ConsistentPair L | IsStableFixpoint A q } (wellFoundedFixpoint A hA) :=
  ⟨isStableFixpoint_wellFoundedFixpoint A hA, fun _ hq ↦ wellFoundedFixpoint_le A hA hq⟩

/-- The Kripke–Kleene fixpoint always lies below or at the well-founded fixpoint. -/
theorem kripkeKleeneFixpoint_le_wellFoundedFixpoint (A : ConsistentPair L →o ConsistentPair L)
    (hA : IsExactApproximator A) :
    kripkeKleeneFixpoint A ≤ wellFoundedFixpoint A hA :=
  kripkeKleeneFixpoint_le_fixed A (map_wellFoundedFixpoint A hA)

end WellFoundedFixpoint

section SeparatingWitnesses

/-- The identity approximator on `Bool`. -/
@[expose]
def idApproxBool : ConsistentPair Bool →o ConsistentPair Bool :=
  OrderHom.id

lemma isExactApproximator_idApproxBool : IsExactApproximator idApproxBool :=
  (isExactApproximator_iff _).mpr fun _ ↦ by simp [idApproxBool]

/-- Witness (1): for the identity approximator on `Bool`, the Kripke–Kleene fixpoint is
`⊥ = ⟨false, true⟩` while the well-founded fixpoint is `ConsistentPair.exact false`, giving strict
separation `kripkeKleeneFixpoint < wellFoundedFixpoint`. -/
theorem kripkeKleene_lt_wellFounded_id :
    kripkeKleeneFixpoint idApproxBool = ⊥ ∧
      wellFoundedFixpoint idApproxBool isExactApproximator_idApproxBool =
        ConsistentPair.exact false ∧
      kripkeKleeneFixpoint idApproxBool <
        wellFoundedFixpoint idApproxBool isExactApproximator_idApproxBool := by
  have hkk : kripkeKleeneFixpoint idApproxBool = ⊥ :=
    le_antisymm (kripkeKleeneFixpoint_le_fixed idApproxBool rfl) bot_le
  have hst : IsStableFixpoint idApproxBool (ConsistentPair.exact false) := by
    refine ⟨rfl, fun _ _ _ ↦ by simp, fun w hw _ ↦ ?_⟩
    simp only [ConsistentPair.fst_exact] at hw
    simp [hw]
  have hle : wellFoundedFixpoint idApproxBool isExactApproximator_idApproxBool ≤
      ConsistentPair.exact false :=
    wellFoundedFixpoint_le idApproxBool isExactApproximator_idApproxBool hst
  have hge : ConsistentPair.exact false ≤
      wellFoundedFixpoint idApproxBool isExactApproximator_idApproxBool := by
    let wf := wellFoundedFixpoint idApproxBool isExactApproximator_idApproxBool
    have hwf := isStableFixpoint_wellFoundedFixpoint idApproxBool isExactApproximator_idApproxBool
    have hwf1 : wf.fst ≤ false := hwf.2.1 false bot_le (by
      rw [ConsistentPair.lowerEval_def]
      simp [idApproxBool])
    have hwf2 : wf.snd ≤ false := hwf.2.2 false hwf1 (by
      rw [ConsistentPair.upperEval_def]
      simp [idApproxBool])
    exact ConsistentPair.le_iff.mpr ⟨by simp, by simpa using hwf2⟩
  have hwf_eq : wellFoundedFixpoint idApproxBool isExactApproximator_idApproxBool =
      ConsistentPair.exact false :=
    le_antisymm hle hge
  refine ⟨hkk, hwf_eq, ?_⟩
  rw [hkk, hwf_eq]
  refine lt_of_le_of_ne bot_le ?_
  intro hbot
  have := congrArg ConsistentPair.snd hbot
  simp at this

/-- Negation approximator $\langle x, y \rangle \mapsto \langle \neg y, \neg x \rangle$ on
`Bool`. -/
@[expose]
def notApproxBool : ConsistentPair Bool →o ConsistentPair Bool where
  toFun p := ConsistentPair.mk' (!p.snd) (!p.fst) (by
    have h := p.le_coord
    cases hx : p.fst <;> cases hy : p.snd <;> simp_all)
  monotone' p q hpq := by
    rw [ConsistentPair.le_iff] at hpq ⊢
    simp only [ConsistentPair.fst_mk', ConsistentPair.snd_mk']
    refine ⟨?_, ?_⟩
    · have h := hpq.2
      cases hp2 : p.snd <;> cases hq2 : q.snd <;> simp_all
    · have h := hpq.1
      cases hp1 : p.fst <;> cases hq1 : q.fst <;> simp_all

lemma isConsistentApproximator_notApproxBool :
    IsConsistentApproximator notApproxBool Bool.not := by
  intro x
  cases x <;> rfl

/-- Witness (2): for the negation approximator on `Bool`, both Kripke–Kleene and well-founded
fixpoints equal `⊥`, and there is no exact stable fixpoint. -/
theorem wellFounded_eq_bot_not :
    kripkeKleeneFixpoint notApproxBool = ⊥ ∧
      wellFoundedFixpoint notApproxBool
          isConsistentApproximator_notApproxBool.isExactApproximator = ⊥ ∧
      ¬ ∃ x : Bool, IsStableFixpoint notApproxBool (ConsistentPair.exact x) := by
  have hfix_bot : notApproxBool (⊥ : ConsistentPair Bool) = ⊥ := by
    apply ConsistentPair.ext <;> rfl
  have hkk : kripkeKleeneFixpoint notApproxBool = ⊥ :=
    le_antisymm (kripkeKleeneFixpoint_le_fixed notApproxBool hfix_bot) bot_le
  have hst_bot : IsStableFixpoint notApproxBool (⊥ : ConsistentPair Bool) := by
    refine ⟨hfix_bot, fun _ _ _ ↦ by simp, fun w hw hpre ↦ ?_⟩
    have hu : ConsistentPair.upperEval notApproxBool (⊥ : ConsistentPair Bool).fst w hw =
        true := by
      rw [ConsistentPair.upperEval_def]
      rfl
    rw [hu] at hpre
    simpa using hpre
  have hwf : wellFoundedFixpoint notApproxBool
      isConsistentApproximator_notApproxBool.isExactApproximator = ⊥ :=
    le_antisymm (wellFoundedFixpoint_le _ _ hst_bot) bot_le
  refine ⟨hkk, hwf, ?_⟩
  rintro ⟨x, hx⟩
  have hnot := ((isStableFixpoint_exact_iff isConsistentApproximator_notApproxBool x).mp hx).1
  cases x <;> simp_all

/-- Coupled negation operator on `Fin 2 → Bool` swapping and negating the two coordinates. -/
@[expose]
def coupledNot (f : Fin 2 → Bool) : Fin 2 → Bool :=
  fun i ↦ !(f (i + 1))

/-- Consistent approximator for `PaperLib.Order.coupledNot` on `Fin 2 → Bool`. -/
@[expose]
def coupledNotApprox :
    ConsistentPair (Fin 2 → Bool) →o ConsistentPair (Fin 2 → Bool) where
  toFun p := ConsistentPair.mk' (coupledNot p.snd) (coupledNot p.fst) fun i ↦ by
    have h := p.le_coord (i + 1)
    cases hx : p.fst (i + 1) <;> cases hy : p.snd (i + 1) <;> simp_all [coupledNot]
  monotone' p q hpq := by
    rw [ConsistentPair.le_iff] at hpq ⊢
    simp only [ConsistentPair.fst_mk', ConsistentPair.snd_mk']
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h : q.snd (i + 1) ≤ p.snd (i + 1) := hpq.2 (i + 1)
      dsimp only [coupledNot]
      cases hp2 : p.snd (i + 1) <;> cases hq2 : q.snd (i + 1) <;> simp_all
    · have h : p.fst (i + 1) ≤ q.fst (i + 1) := hpq.1 (i + 1)
      dsimp only [coupledNot]
      cases hp1 : p.fst (i + 1) <;> cases hq1 : q.fst (i + 1) <;> simp_all

lemma isConsistentApproximator_coupledNotApprox :
    IsConsistentApproximator coupledNotApprox coupledNot := fun _ ↦
  ConsistentPair.ext rfl rfl

/-- Witness (3): for the coupled negation approximator on `Fin 2 → Bool`, the well-founded
fixpoint is `⊥` while there exist two distinct exact stable fixpoints. -/
theorem exists_two_exact_stableFixpoints_coupledNot :
    wellFoundedFixpoint coupledNotApprox
        isConsistentApproximator_coupledNotApprox.isExactApproximator = ⊥ ∧
      ∃ x₁ x₂ : Fin 2 → Bool, x₁ ≠ x₂ ∧
        IsStableFixpoint coupledNotApprox (ConsistentPair.exact x₁) ∧
        IsStableFixpoint coupledNotApprox (ConsistentPair.exact x₂) := by
  have hfix_bot : coupledNotApprox (⊥ : ConsistentPair (Fin 2 → Bool)) = ⊥ := by
    refine ConsistentPair.ext ?_ ?_ <;> exact funext fun i ↦ by revert i; decide
  have hst_bot : IsStableFixpoint coupledNotApprox (⊥ : ConsistentPair (Fin 2 → Bool)) := by
    refine ⟨hfix_bot, fun _ _ _ ↦ by simp, fun w hw hpre ↦ ?_⟩
    have hu : ConsistentPair.upperEval coupledNotApprox
        (⊥ : ConsistentPair (Fin 2 → Bool)).fst w hw = (⊤ : Fin 2 → Bool) := by
      rw [ConsistentPair.upperEval_def]
      funext i
      change !((⊥ : ConsistentPair (Fin 2 → Bool)).fst (i + 1)) = true
      simp
    rw [hu] at hpre
    simpa using hpre
  have hwf : wellFoundedFixpoint coupledNotApprox
      isConsistentApproximator_coupledNotApprox.isExactApproximator = ⊥ :=
    le_antisymm (wellFoundedFixpoint_le _ _ hst_bot) bot_le
  let x₁ : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let x₂ : Fin 2 → Bool := fun i ↦ decide (i = 1)
  have hx₁_fix : coupledNot x₁ = x₁ := funext fun i ↦ by revert i; decide
  have hx₂_fix : coupledNot x₂ = x₂ := funext fun i ↦ by revert i; decide
  have hx₁_st : IsStableFixpoint coupledNotApprox (ConsistentPair.exact x₁) := by
    refine (isStableFixpoint_exact_iff isConsistentApproximator_coupledNotApprox x₁).mpr
      ⟨hx₁_fix, fun z hz hpre ↦ ?_⟩
    have hlow : ConsistentPair.lowerEval coupledNotApprox z x₁ hz = x₁ := by
      rw [ConsistentPair.lowerEval_def]
      exact hx₁_fix
    rw [hlow] at hpre
    exact hpre
  have hx₂_st : IsStableFixpoint coupledNotApprox (ConsistentPair.exact x₂) := by
    refine (isStableFixpoint_exact_iff isConsistentApproximator_coupledNotApprox x₂).mpr
      ⟨hx₂_fix, fun z hz hpre ↦ ?_⟩
    have hlow : ConsistentPair.lowerEval coupledNotApprox z x₂ hz = x₂ := by
      rw [ConsistentPair.lowerEval_def]
      exact hx₂_fix
    rw [hlow] at hpre
    exact hpre
  have hne : x₁ ≠ x₂ := by
    intro h
    have := congrFun h 0
    revert this
    decide
  exact ⟨hwf, x₁, x₂, hne, hx₁_st, hx₂_st⟩

end SeparatingWitnesses

end PaperLib.Order
