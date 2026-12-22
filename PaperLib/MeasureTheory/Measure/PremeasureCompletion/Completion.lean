module

public import PaperLib.MeasureTheory.Measure.PremeasureCompletion.Basic

import TauCeti.MeasureTheory.Measure.AddContent.Basic

/-!
# Boolean Algebra Structure and Extended Valuation on Premeasure Completions

This module lifts the Boolean algebra operations and finite additive content from
`PaperLib.MeasureTheory.PremeasureSet hΩ m` to its Hausdorff metric completion
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m` under
`[PaperLib.MeasureTheory.AddContent.IsFinite m]` alone (without assuming countable additivity):

1. **Boolean algebra structure and canonical embedding
   (`PaperLib.MeasureTheory.PremeasureCompletion`)**:
   lifts complementation, binary join, binary meet, set difference, and Heyting implication via
   `UniformSpace.Completion.map` and `UniformSpace.Completion.map₂`, establishes the
   `BooleanAlgebra` axioms by density and continuity (`UniformSpace.Completion.induction_on`,
   `induction_on₂`, `induction_on₃`), constructs the canonical `BoundedLatticeHom`
   `PaperLib.MeasureTheory.PremeasureCompletion.coeHom`, proves isometry of complementation,
   $2$-Lipschitz and joint additive distance bounds for the binary Boolean operations, continuity,
   and sequential lifting formulas along `PaperLib.UniformSpace.Completion.ofCauchySeq`.
2. **Extended valuation (`PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal`,
   `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure`)**: extends
   $A \mapsto m(A).\mathrm{toReal}$ to `barMeasureReal` and sets
   `barMeasure := ENNReal.ofReal ∘ barMeasureReal`, proves $\bar{m}(E) = \bar{d}(E, \bot)$,
   strict positivity ($\bar{m}(E) = 0 \iff E = \bot$), the distance–valuation identity
   $\bar{d}(E, F) = \bar{m}(E \triangle F)$, order and disjointness criteria, monotonicity,
   subadditivity, modularity, finite additivity, complementation, $1$-Lipschitz regularity, and
   `Nontrivial (PremeasureCompletion hΩ m) ↔ m Set.univ ≠ 0`.
3. **Concrete witnesses on `ℝ`**: nontriviality, unit mass, and strict separation
   $\bot < \iota([0, 1/2]) < \top$ for Lebesgue measure restricted to $[0, 1]$, together with a
   subsingleton witness for the zero measure.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.PremeasureCompletion`,
  `PaperLib.MeasureTheory.PremeasureCompletion.instBooleanAlgebra`,
  `PaperLib.MeasureTheory.PremeasureCompletion.coeHom`,
  `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal`,
  `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure`

## Main results

- `PaperLib.MeasureTheory.PremeasureCompletion.isometry_compl`,
  `PaperLib.MeasureTheory.PremeasureCompletion.lipschitzWith_sup`,
  `PaperLib.MeasureTheory.PremeasureCompletion.lipschitzWith_inf`,
  `PaperLib.MeasureTheory.PremeasureCompletion.lipschitzWith_sdiff`,
  `PaperLib.MeasureTheory.PremeasureCompletion.lipschitzWith_symmDiff`
- `PaperLib.MeasureTheory.PremeasureCompletion.ofCauchySeq_compl`,
  `PaperLib.MeasureTheory.PremeasureCompletion.ofCauchySeq_sup`,
  `PaperLib.MeasureTheory.PremeasureCompletion.ofCauchySeq_inf`,
  `PaperLib.MeasureTheory.PremeasureCompletion.ofCauchySeq_sdiff`,
  `PaperLib.MeasureTheory.PremeasureCompletion.ofCauchySeq_symmDiff`
- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal_eq_dist_bot`,
  `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure_eq_zero_iff`,
  `PaperLib.MeasureTheory.PremeasureCompletion.dist_eq_barMeasureReal_symmDiff`,
  `PaperLib.MeasureTheory.PremeasureCompletion.edist_eq_barMeasure_symmDiff`,
  `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure_sup_add_barMeasure_inf`,
  `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure_finsetSup_of_disjoint`,
  `PaperLib.MeasureTheory.PremeasureCompletion.lipschitzWith_barMeasureReal`,
  `PaperLib.MeasureTheory.PremeasureCompletion.nontrivial_iff`

## References

- Paul R. Halmos, *Measure Theory*, Springer-Verlag New York, 1950,
  `doi:10.1007/978-1-4684-9440-2`.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`.
- Donald L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, Springer New York, 2013,
  `doi:10.1007/978-1-4614-6956-8`.
* Jun Tanaka, Peter F. McLoughlin, *Construction of A Lattice on the completion space of an
  algebra and an isomorphism to its Caratheodory Extension*, arXiv:0806.2940 (2008) (source
  licensed under CC BY 3.0).
-/

public section

open scoped ENNReal symmDiff Topology NNReal Function
open Set Filter

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open _root_.UniformSpace

/-- The Hausdorff metric completion of `PaperLib.MeasureTheory.PremeasureSet hΩ m` for a finite
additive content $m$ on a set algebra $\Omega$. -/
abbrev PremeasureCompletion {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω)
    (m : AddContent ℝ≥0∞ Ω) [AddContent.IsFinite m] : Type _ :=
  _root_.UniformSpace.Completion (PremeasureSet hΩ m)

namespace PremeasureCompletion

/-! ### 1. Boolean Algebra Structure, Coercion Homomorphism, and Continuity -/

section BooleanAlgebra

variable {X : Type*} {Ω : Set (Set X)} {hΩ : IsSetAlgebra Ω} {m : AddContent ℝ≥0∞ Ω}
  [AddContent.IsFinite m]

private lemma uc_compl :
    UniformContinuous (Compl.compl : PremeasureSet hΩ m → PremeasureSet hΩ m) :=
  PremeasureSet.isometry_compl.uniformContinuous

private lemma uc_sup : UniformContinuous₂ (fun A B : PremeasureSet hΩ m ↦ A ⊔ B) :=
  PremeasureSet.lipschitzWith_sup.uniformContinuous

private lemma uc_inf : UniformContinuous₂ (fun A B : PremeasureSet hΩ m ↦ A ⊓ B) :=
  PremeasureSet.lipschitzWith_inf.uniformContinuous

private lemma uc_sdiff : UniformContinuous₂ (fun A B : PremeasureSet hΩ m ↦ A \ B) :=
  PremeasureSet.lipschitzWith_sdiff.uniformContinuous

private lemma uc_symmDiff : UniformContinuous₂ (fun A B : PremeasureSet hΩ m ↦ A ∆ B) :=
  PremeasureSet.lipschitzWith_symmDiff.uniformContinuous

private lemma uc_himp : UniformContinuous₂ (fun A B : PremeasureSet hΩ m ↦ A ⇨ B) := by
  have hfn : Function.uncurry (fun A B : PremeasureSet hΩ m ↦ A ⇨ B) =
      Function.uncurry (fun A B : PremeasureSet hΩ m ↦ A ⊔ B) ∘
        fun p : PremeasureSet hΩ m × PremeasureSet hΩ m ↦ (p.2, p.1ᶜ) := by
    ext1 p; exact _root_.himp_eq
  rw [UniformContinuous₂, hfn]
  exact UniformContinuous.comp uc_sup
    (uniformContinuous_snd.prodMk (uc_compl.comp uniformContinuous_fst))

private lemma map₂_inf_idem (x : PremeasureCompletion hΩ m) : Completion.map₂ (· ⊓ ·) x x = x := by
  refine Completion.induction_on x
    (isClosed_eq (Completion.continuous_map₂ continuous_id continuous_id) continuous_id)
    fun a ↦ by rw [Completion.map₂_coe_coe _ _ _ uc_inf, inf_idem]

private lemma map₂_inf_comm (x y : PremeasureCompletion hΩ m) :
    Completion.map₂ (· ⊓ ·) x y = Completion.map₂ (· ⊓ ·) y x := by
  refine Completion.induction_on₂ x y
    (isClosed_eq (Completion.continuous_map₂ continuous_fst continuous_snd)
      (Completion.continuous_map₂ continuous_snd continuous_fst))
    fun a b ↦ by simp only [Completion.map₂_coe_coe _ _ _ uc_inf, inf_comm]

private lemma map₂_inf_assoc (x y z : PremeasureCompletion hΩ m) :
    Completion.map₂ (· ⊓ ·) (Completion.map₂ (· ⊓ ·) x y) z =
      Completion.map₂ (· ⊓ ·) x (Completion.map₂ (· ⊓ ·) y z) := by
  refine Completion.induction_on₃ x y z (isClosed_eq
    (Completion.continuous_map₂
      (Completion.continuous_map₂ continuous_fst (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd))
    (Completion.continuous_map₂ continuous_fst
      (Completion.continuous_map₂ (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd))))
    fun a b c ↦ by simp only [Completion.map₂_coe_coe _ _ _ uc_inf, inf_assoc]

private lemma map₂_inf_sup_self (x y : PremeasureCompletion hΩ m) :
    Completion.map₂ (· ⊓ ·) x (Completion.map₂ (· ⊔ ·) x y) = x := by
  refine Completion.induction_on₂ x y
    (isClosed_eq (Completion.continuous_map₂ continuous_fst
      (Completion.continuous_map₂ continuous_fst continuous_snd)) continuous_fst)
    fun a b ↦ by
      simp only [Completion.map₂_coe_coe _ _ _ uc_sup, Completion.map₂_coe_coe _ _ _ uc_inf,
        inf_sup_self]

private lemma map₂_sup_comm (x y : PremeasureCompletion hΩ m) :
    Completion.map₂ (· ⊔ ·) x y = Completion.map₂ (· ⊔ ·) y x := by
  refine Completion.induction_on₂ x y
    (isClosed_eq (Completion.continuous_map₂ continuous_fst continuous_snd)
      (Completion.continuous_map₂ continuous_snd continuous_fst))
    fun a b ↦ by simp only [Completion.map₂_coe_coe _ _ _ uc_sup, sup_comm]

private lemma map₂_le_sup_inf (x y z : PremeasureCompletion hΩ m) :
    Completion.map₂ (· ⊓ ·)
        (Completion.map₂ (· ⊓ ·) (Completion.map₂ (· ⊔ ·) x y) (Completion.map₂ (· ⊔ ·) x z))
        (Completion.map₂ (· ⊔ ·) x (Completion.map₂ (· ⊓ ·) y z)) =
      Completion.map₂ (· ⊓ ·) (Completion.map₂ (· ⊔ ·) x y) (Completion.map₂ (· ⊔ ·) x z) := by
  refine Completion.induction_on₃ x y z (isClosed_eq
    (Completion.continuous_map₂
      (Completion.continuous_map₂
        (Completion.continuous_map₂ continuous_fst (continuous_fst.comp continuous_snd))
        (Completion.continuous_map₂ continuous_fst (continuous_snd.comp continuous_snd)))
      (Completion.continuous_map₂ continuous_fst
        (Completion.continuous_map₂ (continuous_fst.comp continuous_snd)
          (continuous_snd.comp continuous_snd))))
    (Completion.continuous_map₂
      (Completion.continuous_map₂ continuous_fst (continuous_fst.comp continuous_snd))
      (Completion.continuous_map₂ continuous_fst (continuous_snd.comp continuous_snd))))
    fun a b c ↦ by
      simp only [Completion.map₂_coe_coe _ _ _ uc_sup, Completion.map₂_coe_coe _ _ _ uc_inf,
        ← sup_inf_left, inf_idem]

private lemma map₂_inf_compl_self (x : PremeasureCompletion hΩ m) :
    Completion.map₂ (· ⊓ ·) x (Completion.map Compl.compl x) =
      ((⊥ : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) := by
  refine Completion.induction_on x
    (isClosed_eq (Completion.continuous_map₂ continuous_id Completion.continuous_map)
      continuous_const)
    fun a ↦ by
      simp only [Completion.map_coe uc_compl, Completion.map₂_coe_coe _ _ _ uc_inf,
        inf_compl_self]

/-- `PaperLib.MeasureTheory.PremeasureCompletion hΩ m` forms a Boolean algebra with lifted
continuous operations and order $E \le F \iff E \sqcap F = E$. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (PremeasureCompletion hΩ m) where
  sup := Completion.map₂ (· ⊔ ·)
  inf := Completion.map₂ (· ⊓ ·)
  compl := Completion.map Compl.compl
  sdiff := Completion.map₂ (· \ ·)
  himp := Completion.map₂ (· ⇨ ·)
  bot := ((⊥ : PremeasureSet hΩ m) : PremeasureCompletion hΩ m)
  top := ((⊤ : PremeasureSet hΩ m) : PremeasureCompletion hΩ m)
  le x y := Completion.map₂ (· ⊓ ·) x y = x
  le_refl x := by exact map₂_inf_idem x
  le_trans _ _ _ hxy hyz := by rw [← hxy, map₂_inf_assoc, hyz, hxy]
  le_antisymm _ _ hxy hyx := by rw [← hxy, map₂_inf_comm, hyx]
  le_sup_left x y := by exact map₂_inf_sup_self x y
  le_sup_right x y := by rw [map₂_sup_comm]; exact map₂_inf_sup_self y x
  sup_le x y z hxz hyz := by
    have hd : Completion.map₂ (· ⊓ ·) (Completion.map₂ (· ⊔ ·) x y) z =
        Completion.map₂ (· ⊔ ·) (Completion.map₂ (· ⊓ ·) x z) (Completion.map₂ (· ⊓ ·) y z) := by
      refine Completion.induction_on₃ x y z (isClosed_eq
        (Completion.continuous_map₂
          (Completion.continuous_map₂ continuous_fst (continuous_fst.comp continuous_snd))
          (continuous_snd.comp continuous_snd))
        (Completion.continuous_map₂
          (Completion.continuous_map₂ continuous_fst (continuous_snd.comp continuous_snd))
          (Completion.continuous_map₂ (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd))))
        fun a b c ↦ by
          simp only [Completion.map₂_coe_coe _ _ _ uc_sup, Completion.map₂_coe_coe _ _ _ uc_inf,
            inf_sup_right]
    rw [hd, hxz, hyz]
  inf_le_left x y := by rw [map₂_inf_assoc, map₂_inf_comm y x, ← map₂_inf_assoc, map₂_inf_idem]
  inf_le_right x y := by rw [map₂_inf_assoc, map₂_inf_idem]
  le_inf _ _ _ hxy hxz := by rw [← map₂_inf_assoc, hxy, hxz]
  le_sup_inf x y z := by exact map₂_le_sup_inf x y z
  inf_compl_le_bot x := by
    change Completion.map₂ (· ⊓ ·)
        (Completion.map₂ (· ⊓ ·) x (Completion.map Compl.compl x))
        ((⊥ : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) =
      Completion.map₂ (· ⊓ ·) x (Completion.map Compl.compl x)
    rw [map₂_inf_compl_self, map₂_inf_idem]
  top_le_sup_compl x := by
    have hsup : Completion.map₂ (· ⊔ ·) x (Completion.map Compl.compl x) =
        ((⊤ : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) := by
      refine Completion.induction_on x
        (isClosed_eq (Completion.continuous_map₂ continuous_id Completion.continuous_map)
          continuous_const)
        fun a ↦ by
          simp only [Completion.map_coe uc_compl, Completion.map₂_coe_coe _ _ _ uc_sup,
            sup_compl_eq_top]
    change Completion.map₂ (· ⊓ ·) ((⊤ : PremeasureSet hΩ m) : PremeasureCompletion hΩ m)
        (Completion.map₂ (· ⊔ ·) x (Completion.map Compl.compl x)) =
      ((⊤ : PremeasureSet hΩ m) : PremeasureCompletion hΩ m)
    rw [hsup, map₂_inf_idem]
  le_top x := by
    refine Completion.induction_on x
      (isClosed_eq (Completion.continuous_map₂ continuous_id continuous_const) continuous_id)
      fun a ↦ by simp only [Completion.map₂_coe_coe _ _ _ uc_inf, inf_top_eq]
  bot_le x := by
    refine Completion.induction_on x
      (isClosed_eq (Completion.continuous_map₂ continuous_const continuous_id) continuous_const)
      fun a ↦ by simp only [Completion.map₂_coe_coe _ _ _ uc_inf, bot_inf_eq]
  sdiff_eq x y := by
    refine Completion.induction_on₂ x y (isClosed_eq
      (Completion.continuous_map₂ continuous_fst continuous_snd)
      (Completion.continuous_map₂ continuous_fst (Completion.continuous_map.comp continuous_snd)))
      fun a b ↦ by
        rw [Completion.map_coe uc_compl, Completion.map₂_coe_coe a b _ uc_sdiff]
        change ((a \ b : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) =
          Completion.map₂ (· ⊓ ·) (a : PremeasureCompletion hΩ m) (bᶜ : PremeasureSet hΩ m)
        rw [Completion.map₂_coe_coe a bᶜ _ uc_inf, _root_.sdiff_eq]
  himp_eq x y := by
    refine Completion.induction_on₂ x y (isClosed_eq
      (Completion.continuous_map₂ continuous_fst continuous_snd)
      (Completion.continuous_map₂ continuous_snd (Completion.continuous_map.comp continuous_fst)))
      fun a b ↦ by
        rw [Completion.map_coe uc_compl, Completion.map₂_coe_coe a b _ uc_himp]
        change ((a ⇨ b : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) =
          Completion.map₂ (· ⊔ ·) (b : PremeasureCompletion hΩ m) (aᶜ : PremeasureSet hΩ m)
        rw [Completion.map₂_coe_coe b aᶜ _ uc_sup, _root_.himp_eq]

/-- Characterization of the order on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m` via
meet. -/
theorem le_iff_inf_eq {E F : PremeasureCompletion hΩ m} : E ≤ F ↔ E ⊓ F = E := Iff.rfl

/-- Characterization of the order on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m` via
difference. -/
theorem le_iff_sdiff_eq_bot {E F : PremeasureCompletion hΩ m} : E ≤ F ↔ E \ F = ⊥ :=
  sdiff_eq_bot_iff.symm

/-- Canonical bounded lattice homomorphism embedding `PaperLib.MeasureTheory.PremeasureSet hΩ m`
into `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
@[expose] noncomputable def coeHom :
    BoundedLatticeHom (PremeasureSet hΩ m) (PremeasureCompletion hΩ m) where
  toFun := ((↑) : PremeasureSet hΩ m → PremeasureCompletion hΩ m)
  map_sup' A B := by exact (Completion.map₂_coe_coe A B (· ⊔ ·) uc_sup).symm
  map_inf' A B := by exact (Completion.map₂_coe_coe A B (· ⊓ ·) uc_inf).symm
  map_top' := rfl
  map_bot' := rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.PremeasureCompletion.coeHom`. -/
lemma coeHom_def :
    (coeHom (hΩ := hΩ) (m := m) : PremeasureSet hΩ m → PremeasureCompletion hΩ m) =
      ((↑) : PremeasureSet hΩ m → PremeasureCompletion hΩ m) := rfl

/-- Applying `PaperLib.MeasureTheory.PremeasureCompletion.coeHom` yields the completion
coercion. -/
@[simp, grind =]
lemma coeHom_apply (A : PremeasureSet hΩ m) : coeHom A = (A : PremeasureCompletion hΩ m) := rfl

/-- The completion coercion sends $\bot$ to $\bot$. -/
@[simp, grind =] lemma coe_bot : ((⊥ : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) = ⊥ := rfl

/-- The completion coercion sends $\top$ to $\top$. -/
@[simp, grind =] lemma coe_top : ((⊤ : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) = ⊤ := rfl

/-- The completion coercion commutes with complementation. -/
@[simp, grind =] lemma coe_compl (A : PremeasureSet hΩ m) :
    ((Aᶜ : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) = (A : PremeasureCompletion hΩ m)ᶜ :=
  (Completion.map_coe uc_compl A).symm

/-- The completion coercion commutes with binary join. -/
@[simp, grind =] lemma coe_sup (A B : PremeasureSet hΩ m) :
    ((A ⊔ B : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) =
      (A : PremeasureCompletion hΩ m) ⊔ (B : PremeasureCompletion hΩ m) :=
  (Completion.map₂_coe_coe A B (· ⊔ ·) uc_sup).symm

/-- The completion coercion commutes with binary meet. -/
@[simp, grind =] lemma coe_inf (A B : PremeasureSet hΩ m) :
    ((A ⊓ B : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) =
      (A : PremeasureCompletion hΩ m) ⊓ (B : PremeasureCompletion hΩ m) :=
  (Completion.map₂_coe_coe A B (· ⊓ ·) uc_inf).symm

/-- The completion coercion commutes with set difference. -/
@[simp, grind =] lemma coe_sdiff (A B : PremeasureSet hΩ m) :
    ((A \ B : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) =
      (A : PremeasureCompletion hΩ m) \ (B : PremeasureCompletion hΩ m) :=
  (Completion.map₂_coe_coe A B (· \ ·) uc_sdiff).symm

/-- The completion coercion commutes with Heyting implication. -/
@[simp, grind =] lemma coe_himp (A B : PremeasureSet hΩ m) :
    ((A ⇨ B : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) =
      (A : PremeasureCompletion hΩ m) ⇨ (B : PremeasureCompletion hΩ m) :=
  (Completion.map₂_coe_coe A B (· ⇨ ·) uc_himp).symm

/-- The completion coercion commutes with symmetric difference. -/
@[simp, grind =] lemma coe_symmDiff (A B : PremeasureSet hΩ m) :
    ((A ∆ B : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) =
      (A : PremeasureCompletion hΩ m) ∆ (B : PremeasureCompletion hΩ m) :=
  map_symmDiff' coeHom A B

/-- Two elements of `PaperLib.MeasureTheory.PremeasureSet hΩ m` have the same image in
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m` if and only if $m(A \triangle B) = 0$. -/
theorem coe_eq_coe_iff {A B : PremeasureSet hΩ m} :
    (A : PremeasureCompletion hΩ m) = B ↔ m (A.set ∆ B.set) = 0 := by
  have hAB : A.set ∆ B.set ∈ Ω :=
    hΩ.union_mem (hΩ.sdiff_mem A.mem B.mem) (hΩ.sdiff_mem B.mem A.mem)
  rw [← dist_eq_zero, Completion.dist_eq, PremeasureSet.dist_eq,
    ENNReal.toReal_eq_zero_iff, or_iff_left (AddContent.IsFinite.ne_top_of_mem hΩ hAB)]

/-- Complementation $E \mapsto E^c$ is an isometry on
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem isometry_compl : Isometry (fun E : PremeasureCompletion hΩ m ↦ Eᶜ) :=
  PremeasureSet.isometry_compl.completion_map

/-- Complementation preserves distances on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem dist_compl_compl (E F : PremeasureCompletion hΩ m) : dist Eᶜ Fᶜ = dist E F :=
  isometry_compl.dist_eq E F

/-- Continuity of complementation on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
@[continuity, fun_prop]
theorem continuous_compl : Continuous (fun E : PremeasureCompletion hΩ m ↦ Eᶜ) :=
  isometry_compl.continuous

/-- Continuity of binary join on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
@[continuity, fun_prop] theorem continuous_sup :
    Continuous (fun p : PremeasureCompletion hΩ m × PremeasureCompletion hΩ m ↦ p.1 ⊔ p.2) :=
  Completion.continuous_map₂ continuous_fst continuous_snd

/-- Continuity of binary meet on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
@[continuity, fun_prop] theorem continuous_inf :
    Continuous (fun p : PremeasureCompletion hΩ m × PremeasureCompletion hΩ m ↦ p.1 ⊓ p.2) :=
  Completion.continuous_map₂ continuous_fst continuous_snd

/-- Continuity of set difference on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
@[continuity, fun_prop] theorem continuous_sdiff :
    Continuous (fun p : PremeasureCompletion hΩ m × PremeasureCompletion hΩ m ↦ p.1 \ p.2) :=
  Completion.continuous_map₂ continuous_fst continuous_snd

/-- Continuity of symmetric difference on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
@[continuity, fun_prop] theorem continuous_symmDiff :
    Continuous (fun p : PremeasureCompletion hΩ m × PremeasureCompletion hΩ m ↦ p.1 ∆ p.2) := by
  simp only [symmDiff_def]
  exact continuous_sup.comp
    ((continuous_sdiff.comp (continuous_fst.prodMk continuous_snd)).prodMk
      (continuous_sdiff.comp (continuous_snd.prodMk continuous_fst)))

private lemma dist_binOp_le_add
    {op : PremeasureSet hΩ m → PremeasureSet hΩ m → PremeasureSet hΩ m}
    {op' : PremeasureCompletion hΩ m → PremeasureCompletion hΩ m → PremeasureCompletion hΩ m}
    (hop_cont : Continuous (fun p : PremeasureCompletion hΩ m × PremeasureCompletion hΩ m ↦
      op' p.1 p.2))
    (hop_coe : ∀ A B : PremeasureSet hΩ m,
      ((op A B : PremeasureSet hΩ m) : PremeasureCompletion hΩ m) =
        op' (A : PremeasureCompletion hΩ m) B)
    (hop_sub : ∀ A₁ A₂ B₁ B₂ : PremeasureSet hΩ m,
      (op A₁ A₂).set ∆ (op B₁ B₂).set ⊆ (A₁.set ∆ B₁.set) ∪ (A₂.set ∆ B₂.set))
    (E₁ E₂ F₁ F₂ : PremeasureCompletion hΩ m) :
    dist (op' E₁ E₂) (op' F₁ F₂) ≤ dist E₁ F₁ + dist E₂ F₂ := by
  refine Completion.induction_on₂ E₁ E₂
    (isClosed_le (Completion.continuous_dist hop_cont continuous_const)
      ((Completion.continuous_dist continuous_fst continuous_const).add
        (Completion.continuous_dist continuous_snd continuous_const)))
    fun A₁ A₂ ↦ ?_
  refine Completion.induction_on₂ F₁ F₂
    (isClosed_le (Completion.continuous_dist continuous_const hop_cont)
      ((Completion.continuous_dist continuous_const continuous_fst).add
        (Completion.continuous_dist continuous_const continuous_snd)))
    fun B₁ B₂ ↦ ?_
  simp only [← hop_coe, Completion.dist_eq, PremeasureSet.dist_eq]
  have hAB1 : (A₁.set ∆ B₁.set) ∈ Ω :=
    hΩ.union_mem (hΩ.sdiff_mem A₁.mem B₁.mem) (hΩ.sdiff_mem B₁.mem A₁.mem)
  have hAB2 : (A₂.set ∆ B₂.set) ∈ Ω :=
    hΩ.union_mem (hΩ.sdiff_mem A₂.mem B₂.mem) (hΩ.sdiff_mem B₂.mem A₂.mem)
  have hopAB : ((op A₁ A₂).set ∆ (op B₁ B₂).set) ∈ Ω :=
    hΩ.union_mem (hΩ.sdiff_mem (op A₁ A₂).mem (op B₁ B₂).mem)
      (hΩ.sdiff_mem (op B₁ B₂).mem (op A₁ A₂).mem)
  have hle : m ((op A₁ A₂).set ∆ (op B₁ B₂).set) ≤ m (A₁.set ∆ B₁.set) + m (A₂.set ∆ B₂.set) :=
    (addContent_mono hΩ.isSetRing.isSetSemiring hopAB (hΩ.union_mem hAB1 hAB2)
      (hop_sub A₁ A₂ B₁ B₂)).trans (addContent_union_le hΩ.isSetRing hAB1 hAB2)
  exact ENNReal.toReal_le_add hle (AddContent.IsFinite.ne_top_of_mem hΩ hAB1)
    (AddContent.IsFinite.ne_top_of_mem hΩ hAB2)

/-- Joint union distance bound $\bar{d}(E_1 \sqcup E_2, F_1 \sqcup F_2) \le
\bar{d}(E_1, F_1) + \bar{d}(E_2, F_2)$. -/
theorem dist_sup_sup_le (E₁ E₂ F₁ F₂ : PremeasureCompletion hΩ m) :
    dist (E₁ ⊔ E₂) (F₁ ⊔ F₂) ≤ dist E₁ F₁ + dist E₂ F₂ :=
  dist_binOp_le_add continuous_sup coe_sup
    (fun _ _ _ _ ↦ union_symmDiff_union_subset) E₁ E₂ F₁ F₂

/-- Joint intersection distance bound $\bar{d}(E_1 \sqcap E_2, F_1 \sqcap F_2) \le
\bar{d}(E_1, F_1) + \bar{d}(E_2, F_2)$. -/
theorem dist_inf_inf_le (E₁ E₂ F₁ F₂ : PremeasureCompletion hΩ m) :
    dist (E₁ ⊓ E₂) (F₁ ⊓ F₂) ≤ dist E₁ F₁ + dist E₂ F₂ :=
  dist_binOp_le_add continuous_inf coe_inf
    (fun _ _ _ _ _ hx ↦ by
      simp only [PremeasureSet.inf_set, Set.mem_symmDiff, mem_inter_iff, mem_union] at hx ⊢; tauto)
    E₁ E₂ F₁ F₂

/-- Joint set-difference distance bound $\bar{d}(E_1 \setminus E_2, F_1 \setminus F_2) \le
\bar{d}(E_1, F_1) + \bar{d}(E_2, F_2)$. -/
theorem dist_sdiff_sdiff_le (E₁ E₂ F₁ F₂ : PremeasureCompletion hΩ m) :
    dist (E₁ \ E₂) (F₁ \ F₂) ≤ dist E₁ F₁ + dist E₂ F₂ :=
  dist_binOp_le_add continuous_sdiff coe_sdiff
    (fun _ _ _ _ _ hx ↦ by
      simp only [PremeasureSet.sdiff_set, Set.mem_symmDiff, Set.mem_sdiff, mem_union] at hx ⊢
      tauto)
    E₁ E₂ F₁ F₂

/-- Joint symmetric-difference distance bound $\bar{d}(E_1 \triangle E_2, F_1 \triangle F_2) \le
\bar{d}(E_1, F_1) + \bar{d}(E_2, F_2)$. -/
theorem dist_symmDiff_symmDiff_le (E₁ E₂ F₁ F₂ : PremeasureCompletion hΩ m) :
    dist (E₁ ∆ E₂) (F₁ ∆ F₂) ≤ dist E₁ F₁ + dist E₂ F₂ :=
  dist_binOp_le_add continuous_symmDiff coe_symmDiff
    (fun _ _ _ _ ↦ by
      simp only [PremeasureSet.symmDiff_set]
      rw [symmDiff_symmDiff_symmDiff_comm]; exact symmDiff_subset_union)
    E₁ E₂ F₁ F₂

private lemma lipschitzWith_two_of_dist_add
    {op' : PremeasureCompletion hΩ m → PremeasureCompletion hΩ m → PremeasureCompletion hΩ m}
    (hadd : ∀ E₁ E₂ F₁ F₂, dist (op' E₁ E₂) (op' F₁ F₂) ≤ dist E₁ F₁ + dist E₂ F₂) :
    LipschitzWith 2
      (fun p : PremeasureCompletion hΩ m × PremeasureCompletion hΩ m ↦ op' p.1 p.2) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    have hmax : dist p.1 q.1 + dist p.2 q.2 ≤ 2 * dist p q := by
      have h1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
      have h2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
      linarith
    exact (hadd p.1 p.2 q.1 q.2).trans (by norm_cast)

/-- Binary join $(E, F) \mapsto E \sqcup F$ is $2$-Lipschitz on
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m ×
PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem lipschitzWith_sup : LipschitzWith 2
    (fun p : PremeasureCompletion hΩ m × PremeasureCompletion hΩ m ↦ p.1 ⊔ p.2) :=
  lipschitzWith_two_of_dist_add dist_sup_sup_le

/-- Binary meet $(E, F) \mapsto E \sqcap F$ is $2$-Lipschitz on
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m ×
PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem lipschitzWith_inf : LipschitzWith 2
    (fun p : PremeasureCompletion hΩ m × PremeasureCompletion hΩ m ↦ p.1 ⊓ p.2) :=
  lipschitzWith_two_of_dist_add dist_inf_inf_le

/-- Set difference $(E, F) \mapsto E \setminus F$ is $2$-Lipschitz on
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m ×
PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem lipschitzWith_sdiff : LipschitzWith 2
    (fun p : PremeasureCompletion hΩ m × PremeasureCompletion hΩ m ↦ p.1 \ p.2) :=
  lipschitzWith_two_of_dist_add dist_sdiff_sdiff_le

/-- Symmetric difference $(E, F) \mapsto E \triangle F$ is $2$-Lipschitz on
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m ×
PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem lipschitzWith_symmDiff : LipschitzWith 2
    (fun p : PremeasureCompletion hΩ m × PremeasureCompletion hΩ m ↦ p.1 ∆ p.2) :=
  lipschitzWith_two_of_dist_add dist_symmDiff_symmDiff_le

/-- Sequential lifting of complementation along `PaperLib.UniformSpace.Completion.ofCauchySeq`. -/
theorem ofCauchySeq_compl {u : ℕ → PremeasureSet hΩ m} (hu : CauchySeq u) :
    (PaperLib.UniformSpace.Completion.ofCauchySeq u hu)ᶜ =
      PaperLib.UniformSpace.Completion.ofCauchySeq (fun n ↦ (u n)ᶜ)
        (PremeasureSet.isometry_compl.uniformContinuous.comp_cauchySeq hu) :=
  PaperLib.UniformSpace.Completion.map_ofCauchySeq uc_compl hu

/-- Sequential lifting of binary join along `PaperLib.UniformSpace.Completion.ofCauchySeq`. -/
theorem ofCauchySeq_sup {u v : ℕ → PremeasureSet hΩ m} (hu : CauchySeq u) (hv : CauchySeq v) :
    PaperLib.UniformSpace.Completion.ofCauchySeq u hu ⊔
        PaperLib.UniformSpace.Completion.ofCauchySeq v hv =
      PaperLib.UniformSpace.Completion.ofCauchySeq (fun n ↦ u n ⊔ v n)
        (PremeasureSet.lipschitzWith_sup.uniformContinuous.comp_cauchySeq (hu.prodMk hv)) :=
  PaperLib.UniformSpace.Completion.map₂_ofCauchySeq uc_sup hu hv

/-- Sequential lifting of binary meet along `PaperLib.UniformSpace.Completion.ofCauchySeq`. -/
theorem ofCauchySeq_inf {u v : ℕ → PremeasureSet hΩ m} (hu : CauchySeq u) (hv : CauchySeq v) :
    PaperLib.UniformSpace.Completion.ofCauchySeq u hu ⊓
        PaperLib.UniformSpace.Completion.ofCauchySeq v hv =
      PaperLib.UniformSpace.Completion.ofCauchySeq (fun n ↦ u n ⊓ v n)
        (PremeasureSet.lipschitzWith_inf.uniformContinuous.comp_cauchySeq (hu.prodMk hv)) :=
  PaperLib.UniformSpace.Completion.map₂_ofCauchySeq uc_inf hu hv

/-- Sequential lifting of set difference along
`PaperLib.UniformSpace.Completion.ofCauchySeq`. -/
theorem ofCauchySeq_sdiff {u v : ℕ → PremeasureSet hΩ m} (hu : CauchySeq u) (hv : CauchySeq v) :
    PaperLib.UniformSpace.Completion.ofCauchySeq u hu \
        PaperLib.UniformSpace.Completion.ofCauchySeq v hv =
      PaperLib.UniformSpace.Completion.ofCauchySeq (fun n ↦ u n \ v n)
        (PremeasureSet.lipschitzWith_sdiff.uniformContinuous.comp_cauchySeq (hu.prodMk hv)) :=
  PaperLib.UniformSpace.Completion.map₂_ofCauchySeq uc_sdiff hu hv

/-- Sequential lifting of symmetric difference along
`PaperLib.UniformSpace.Completion.ofCauchySeq`. -/
theorem ofCauchySeq_symmDiff {u v : ℕ → PremeasureSet hΩ m} (hu : CauchySeq u)
    (hv : CauchySeq v) :
    PaperLib.UniformSpace.Completion.ofCauchySeq u hu ∆
        PaperLib.UniformSpace.Completion.ofCauchySeq v hv =
      PaperLib.UniformSpace.Completion.ofCauchySeq (fun n ↦ u n ∆ v n)
        (PremeasureSet.lipschitzWith_symmDiff.uniformContinuous.comp_cauchySeq
          (hu.prodMk hv)) := by
  have h1 : PaperLib.UniformSpace.Completion.ofCauchySeq u hu ∆
        PaperLib.UniformSpace.Completion.ofCauchySeq v hv =
      (PaperLib.UniformSpace.Completion.ofCauchySeq u hu \
          PaperLib.UniformSpace.Completion.ofCauchySeq v hv) ⊔
        (PaperLib.UniformSpace.Completion.ofCauchySeq v hv \
          PaperLib.UniformSpace.Completion.ofCauchySeq u hu) := symmDiff_def _ _
  rw [h1, ofCauchySeq_sdiff hu hv, ofCauchySeq_sdiff hv hu, ofCauchySeq_sup]; rfl

end BooleanAlgebra

/-! ### 2. Extended Valuation $\bar{m}$ and Metric–Valuation Identities -/

section Valuation

variable {X : Type*} {Ω : Set (Set X)} {hΩ : IsSetAlgebra Ω} {m : AddContent ℝ≥0∞ Ω}
  [AddContent.IsFinite m]

private lemma uc_measureReal :
    UniformContinuous (fun A : PremeasureSet hΩ m ↦ (m A.set).toReal) :=
  PremeasureSet.lipschitzWith_measureReal.uniformContinuous

/-- Extended real-valued valuation $\bar{m}(E)$ on
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m`, obtained by uniformly extending
$A \mapsto m(A).\mathrm{toReal}$ to the completion. -/
@[expose] noncomputable def barMeasureReal (E : PremeasureCompletion hΩ m) : ℝ :=
  _root_.UniformSpace.Completion.extension (fun A : PremeasureSet hΩ m ↦ (m A.set).toReal) E

/-- Definitional unfolding of `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal`. -/
lemma barMeasureReal_def (E : PremeasureCompletion hΩ m) :
    E.barMeasureReal =
      _root_.UniformSpace.Completion.extension
        (fun A : PremeasureSet hΩ m ↦ (m A.set).toReal) E :=
  rfl

/-- Extended `ℝ≥0∞`-valued valuation $\bar{m}(E) := \mathrm{ofReal}(\bar{m}_{\mathbb{R}}(E))$
on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
@[expose] noncomputable def barMeasure (E : PremeasureCompletion hΩ m) : ℝ≥0∞ :=
  ENNReal.ofReal E.barMeasureReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure`. -/
lemma barMeasure_def (E : PremeasureCompletion hΩ m) :
    E.barMeasure = ENNReal.ofReal E.barMeasureReal := rfl

/-- Evaluating `barMeasureReal` on `A : PaperLib.MeasureTheory.PremeasureSet hΩ m` yields
`(m A.set).toReal`. -/
@[simp, grind =] theorem barMeasureReal_coe (A : PremeasureSet hΩ m) :
    barMeasureReal (A : PremeasureCompletion hΩ m) = (m A.set).toReal :=
  Completion.extension_coe uc_measureReal A

/-- Evaluating `barMeasure` on `A : PaperLib.MeasureTheory.PremeasureSet hΩ m` yields
`m A.set`. -/
@[simp, grind =] theorem barMeasure_coe (A : PremeasureSet hΩ m) :
    barMeasure (A : PremeasureCompletion hΩ m) = m A.set := by
  rw [barMeasure_def, barMeasureReal_coe,
    ENNReal.ofReal_toReal (AddContent.IsFinite.ne_top_of_mem hΩ A.mem)]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal` is $1$-Lipschitz. -/
theorem lipschitzWith_barMeasureReal : LipschitzWith 1 (barMeasureReal (hΩ := hΩ) (m := m)) :=
  PremeasureSet.lipschitzWith_measureReal.completion_extension

/-- Continuity of `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal`. -/
@[continuity, fun_prop]
theorem continuous_barMeasureReal : Continuous (barMeasureReal (hΩ := hΩ) (m := m)) :=
  lipschitzWith_barMeasureReal.continuous

/-- $1$-Lipschitz bound $|\bar{m}(E) - \bar{m}(F)| \le \bar{d}(E, F)$. -/
theorem abs_barMeasureReal_sub_le_dist (E F : PremeasureCompletion hΩ m) :
    |E.barMeasureReal - F.barMeasureReal| ≤ dist E F := by
  simpa [Real.dist_eq] using lipschitzWith_barMeasureReal.dist_le_mul E F

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal` equals the completion distance
to $\bot$. -/
theorem barMeasureReal_eq_dist_bot (E : PremeasureCompletion hΩ m) :
    E.barMeasureReal = dist E ⊥ := by
  refine Completion.induction_on E
    (isClosed_eq continuous_barMeasureReal
      (Completion.continuous_dist continuous_id continuous_const))
    fun A ↦ by
      rw [barMeasureReal_coe, ← coe_bot (hΩ := hΩ) (m := m), Completion.dist_eq,
        PremeasureSet.dist_bot_right]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal` is everywhere nonnegative. -/
theorem barMeasureReal_nonneg (E : PremeasureCompletion hΩ m) : 0 ≤ E.barMeasureReal := by
  rw [barMeasureReal_eq_dist_bot]; exact dist_nonneg

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal` is bounded above by
$(m(X)).\mathrm{toReal}$. -/
theorem barMeasureReal_le_univ (E : PremeasureCompletion hΩ m) :
    E.barMeasureReal ≤ (m Set.univ).toReal := by
  refine Completion.induction_on E (isClosed_le continuous_barMeasureReal continuous_const)
    fun A ↦ ?_
  rw [barMeasureReal_coe]
  exact ENNReal.toReal_mono (AddContent.IsFinite.univ_ne_top (m := m))
    (addContent_mono hΩ.isSetRing.isSetSemiring A.mem hΩ.univ_mem (subset_univ A.set))

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure` never takes the value $\infty$. -/
theorem barMeasure_ne_top (E : PremeasureCompletion hΩ m) : E.barMeasure ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure` is strictly less than $\infty$. -/
theorem barMeasure_lt_top (E : PremeasureCompletion hΩ m) : E.barMeasure < ∞ :=
  (barMeasure_ne_top E).lt_top

/-- Converting `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure` via `ENNReal.toReal`
recovers `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal`. -/
@[simp, grind =] theorem toReal_barMeasure (E : PremeasureCompletion hΩ m) :
    E.barMeasure.toReal = E.barMeasureReal :=
  ENNReal.toReal_ofReal (barMeasureReal_nonneg E)

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure` is bounded above by $m(X)$. -/
theorem barMeasure_le_univ (E : PremeasureCompletion hΩ m) : E.barMeasure ≤ m Set.univ := by
  rw [barMeasure_def, ← ENNReal.ofReal_toReal (AddContent.IsFinite.univ_ne_top (m := m))]
  exact ENNReal.ofReal_le_ofReal (barMeasureReal_le_univ E)

/-- Sequential convergence of real-valued content along a Cauchy sequence to `barMeasureReal`. -/
theorem tendsto_barMeasureReal_ofCauchySeq (u : ℕ → PremeasureSet hΩ m) (hu : CauchySeq u) :
    Tendsto (fun n ↦ (m (u n).set).toReal) atTop
      (𝓝 (barMeasureReal (PaperLib.UniformSpace.Completion.ofCauchySeq u hu))) :=
  PaperLib.UniformSpace.Completion.tendsto_extension_ofCauchySeq uc_measureReal hu

/-- Sequential limit formula for `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal`. -/
theorem barMeasureReal_ofCauchySeq (u : ℕ → PremeasureSet hΩ m) (hu : CauchySeq u) :
    barMeasureReal (PaperLib.UniformSpace.Completion.ofCauchySeq u hu) =
      limUnder atTop (fun n ↦ (m (u n).set).toReal) :=
  PaperLib.UniformSpace.Completion.extension_ofCauchySeq uc_measureReal hu

/-- Sequential convergence of `m (u n).set` along a Cauchy sequence to `barMeasure`. -/
theorem tendsto_barMeasure_ofCauchySeq (u : ℕ → PremeasureSet hΩ m) (hu : CauchySeq u) :
    Tendsto (fun n ↦ m (u n).set) atTop
      (𝓝 (barMeasure (PaperLib.UniformSpace.Completion.ofCauchySeq u hu))) := by
  have hof := ENNReal.tendsto_ofReal (tendsto_barMeasureReal_ofCauchySeq u hu)
  have hfun : (fun n ↦ ENNReal.ofReal (m (u n).set).toReal) = (fun n ↦ m (u n).set) := by
    ext n; exact ENNReal.ofReal_toReal (AddContent.IsFinite.ne_top_of_mem hΩ (u n).mem)
  rwa [hfun, ← barMeasure_def] at hof

/-- Sequential limit formula for `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure`. -/
theorem barMeasure_ofCauchySeq (u : ℕ → PremeasureSet hΩ m) (hu : CauchySeq u) :
    barMeasure (PaperLib.UniformSpace.Completion.ofCauchySeq u hu) =
      limUnder atTop (fun n ↦ m (u n).set) :=
  (tendsto_barMeasure_ofCauchySeq u hu).limUnder_eq.symm

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal` vanishes at $\bot$. -/
@[simp, grind =]
theorem barMeasureReal_bot : (⊥ : PremeasureCompletion hΩ m).barMeasureReal = 0 := by
  rw [barMeasureReal_eq_dist_bot, dist_self]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure` vanishes at $\bot$. -/
@[simp, grind =] theorem barMeasure_bot : (⊥ : PremeasureCompletion hΩ m).barMeasure = 0 := by
  rw [barMeasure_def, barMeasureReal_bot, ENNReal.ofReal_zero]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasureReal` at $\top$ equals
$(m(X)).\mathrm{toReal}$. -/
theorem barMeasureReal_top :
    (⊤ : PremeasureCompletion hΩ m).barMeasureReal = (m Set.univ).toReal := by
  rw [← coe_top (hΩ := hΩ) (m := m), barMeasureReal_coe, PremeasureSet.top_set]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure` at $\top$ equals $m(X)$. -/
theorem barMeasure_top : (⊤ : PremeasureCompletion hΩ m).barMeasure = m Set.univ := by
  rw [← coe_top (hΩ := hΩ) (m := m), barMeasure_coe, PremeasureSet.top_set]

/-- Strict positivity of `barMeasureReal`: $\bar{m}_{\mathbb{R}}(E) = 0 \iff E = \bot$. -/
@[simp, grind =] theorem barMeasureReal_eq_zero_iff {E : PremeasureCompletion hΩ m} :
    E.barMeasureReal = 0 ↔ E = ⊥ := by
  rw [barMeasureReal_eq_dist_bot, dist_eq_zero]

/-- Strict positivity of `barMeasure`: $\bar{m}(E) = 0 \iff E = \bot$. -/
@[simp, grind =] theorem barMeasure_eq_zero_iff {E : PremeasureCompletion hΩ m} :
    E.barMeasure = 0 ↔ E = ⊥ := by
  rw [barMeasure_def, ENNReal.ofReal_eq_zero, ← barMeasureReal_eq_zero_iff]
  exact ⟨fun h ↦ le_antisymm h (barMeasureReal_nonneg E), fun h ↦ h.le⟩

/-- Order criterion via `barMeasure`: $E \le F \iff \bar{m}(E \setminus F) = 0$. -/
theorem le_iff_barMeasure_sdiff {E F : PremeasureCompletion hΩ m} :
    E ≤ F ↔ (E \ F).barMeasure = 0 := by
  rw [le_iff_sdiff_eq_bot, barMeasure_eq_zero_iff]

/-- Inclusion criterion on embedded elements of `PaperLib.MeasureTheory.PremeasureSet hΩ m`. -/
theorem coe_le_coe_iff {A B : PremeasureSet hΩ m} :
    (A : PremeasureCompletion hΩ m) ≤ B ↔ m (A.set \ B.set) = 0 := by
  rw [le_iff_barMeasure_sdiff, ← coe_sdiff, barMeasure_coe, PremeasureSet.sdiff_set]

/-- Disjointness criterion via `barMeasure`:
$\mathrm{Disjoint}\; E\; F \iff \bar{m}(E \sqcap F) = 0$. -/
theorem disjoint_iff_barMeasure_inf {E F : PremeasureCompletion hΩ m} :
    Disjoint E F ↔ (E ⊓ F).barMeasure = 0 := by
  rw [disjoint_iff, barMeasure_eq_zero_iff]

/-- Modularity of `barMeasureReal`:
$\bar{m}_{\mathbb{R}}(E \sqcup F) + \bar{m}_{\mathbb{R}}(E \sqcap F)
= \bar{m}_{\mathbb{R}}(E) + \bar{m}_{\mathbb{R}}(F)$. -/
theorem barMeasureReal_sup_add_barMeasureReal_inf (E F : PremeasureCompletion hΩ m) :
    (E ⊔ F).barMeasureReal + (E ⊓ F).barMeasureReal = E.barMeasureReal + F.barMeasureReal := by
  refine Completion.induction_on₂ E F
    (isClosed_eq
      ((continuous_barMeasureReal.comp continuous_sup).add
        (continuous_barMeasureReal.comp continuous_inf))
      ((continuous_barMeasureReal.comp continuous_fst).add
        (continuous_barMeasureReal.comp continuous_snd)))
    fun A B ↦ ?_
  simp only [← coe_sup (hΩ := hΩ) (m := m), ← coe_inf (hΩ := hΩ) (m := m),
    barMeasureReal_coe, PremeasureSet.sup_set, PremeasureSet.inf_set]
  have hAB := addContent_union_add_inter (m := m) hΩ.isSetRing A.mem B.mem
  have h1 := ENNReal.toReal_add
    (AddContent.IsFinite.ne_top_of_mem (m := m) hΩ (hΩ.union_mem A.mem B.mem))
    (AddContent.IsFinite.ne_top_of_mem (m := m) hΩ (hΩ.inter_mem A.mem B.mem))
  have h2 := ENNReal.toReal_add
    (AddContent.IsFinite.ne_top_of_mem (m := m) hΩ A.mem)
    (AddContent.IsFinite.ne_top_of_mem (m := m) hΩ B.mem)
  rw [← h1, ← h2, hAB]

/-- Modularity of `barMeasure`: $\bar{m}(E \sqcup F) + \bar{m}(E \sqcap F) =
\bar{m}(E) + \bar{m}(F)$. -/
theorem barMeasure_sup_add_barMeasure_inf (E F : PremeasureCompletion hΩ m) :
    (E ⊔ F).barMeasure + (E ⊓ F).barMeasure = E.barMeasure + F.barMeasure := by
  rw [barMeasure_def, barMeasure_def, barMeasure_def, barMeasure_def,
    ← ENNReal.ofReal_add (barMeasureReal_nonneg (E ⊔ F)) (barMeasureReal_nonneg (E ⊓ F)),
    ← ENNReal.ofReal_add (barMeasureReal_nonneg E) (barMeasureReal_nonneg F),
    barMeasureReal_sup_add_barMeasureReal_inf]

/-- Finite subadditivity of `barMeasure`: $\bar{m}(E \sqcup F) \le \bar{m}(E) + \bar{m}(F)$. -/
theorem barMeasure_sup_le (E F : PremeasureCompletion hΩ m) :
    (E ⊔ F).barMeasure ≤ E.barMeasure + F.barMeasure := by
  rw [← barMeasure_sup_add_barMeasure_inf E F]; exact le_self_add

/-- Finite additivity of `barMeasure` for disjoint elements. -/
theorem barMeasure_sup_of_disjoint {E F : PremeasureCompletion hΩ m} (h : Disjoint E F) :
    (E ⊔ F).barMeasure = E.barMeasure + F.barMeasure := by
  have hmod := barMeasure_sup_add_barMeasure_inf E F
  rwa [h.eq_bot, barMeasure_bot, add_zero] at hmod

/-- Monotonicity of `barMeasure`: $E \le F \implies \bar{m}(E) \le \bar{m}(F)$. -/
theorem barMeasure_mono {E F : PremeasureCompletion hΩ m} (h : E ≤ F) :
    E.barMeasure ≤ F.barMeasure := by
  rw [← sup_sdiff_cancel_right h, barMeasure_sup_of_disjoint disjoint_sdiff_self_right]
  exact le_self_add

/-- Monotonicity of `barMeasureReal`: $E \le F \implies \bar{m}_{\mathbb{R}}(E) \le
\bar{m}_{\mathbb{R}}(F)$. -/
theorem barMeasureReal_mono {E F : PremeasureCompletion hΩ m} (h : E ≤ F) :
    E.barMeasureReal ≤ F.barMeasureReal := by
  simpa only [toReal_barMeasure] using ENNReal.toReal_mono (barMeasure_ne_top F) (barMeasure_mono h)

/-- Difference formula $\bar{m}(F \setminus E) = \bar{m}(F) - \bar{m}(E)$ when $E \le F$. -/
theorem barMeasure_sdiff_of_le {E F : PremeasureCompletion hΩ m} (h : E ≤ F) :
    (F \ E).barMeasure = F.barMeasure - E.barMeasure := by
  have hsup := congrArg barMeasure (sup_sdiff_cancel_right h)
  rw [barMeasure_sup_of_disjoint disjoint_sdiff_self_right] at hsup
  rw [← hsup, ENNReal.add_sub_cancel_left (barMeasure_ne_top E)]

/-- Finite additivity of `barMeasure` over finite disjoint suprema. -/
theorem barMeasure_finsetSup_of_disjoint {ι : Type*} (s : Finset ι)
    (f : ι → PremeasureCompletion hΩ m) (hf : (s : Set ι).PairwiseDisjoint f) :
    (s.sup f).barMeasure = ∑ i ∈ s, (f i).barMeasure := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint (f a) (s.sup f) := Finset.disjoint_sup_right.mpr fun b hb ↦
      hf (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (ne_of_mem_of_not_mem hb ha).symm
    rw [Finset.sup_insert, Finset.sum_insert ha, barMeasure_sup_of_disjoint hdisj,
      ih (hf.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

/-- Partition identity $\bar{m}(E) + \bar{m}(E^c) = \bar{m}(\top)$ on
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem barMeasure_add_compl (E : PremeasureCompletion hΩ m) :
    E.barMeasure + Eᶜ.barMeasure = (⊤ : PremeasureCompletion hΩ m).barMeasure := by
  rw [← barMeasure_sup_of_disjoint disjoint_compl_right, sup_compl_eq_top]

/-- Complementation formula $\bar{m}(E^c) = \bar{m}(\top) - \bar{m}(E)$ on
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem barMeasure_compl (E : PremeasureCompletion hΩ m) :
    Eᶜ.barMeasure = (⊤ : PremeasureCompletion hΩ m).barMeasure - E.barMeasure := by
  rw [← barMeasure_add_compl E, ENNReal.add_sub_cancel_left (barMeasure_ne_top E)]

/-- Partition identity $\bar{m}_{\mathbb{R}}(E) + \bar{m}_{\mathbb{R}}(E^c) =
\bar{m}_{\mathbb{R}}(\top)$ in $\mathbb{R}$. -/
theorem barMeasureReal_add_compl (E : PremeasureCompletion hΩ m) :
    E.barMeasureReal + Eᶜ.barMeasureReal = (⊤ : PremeasureCompletion hΩ m).barMeasureReal := by
  have h := congrArg ENNReal.toReal (barMeasure_add_compl E)
  rwa [ENNReal.toReal_add (barMeasure_ne_top E) (barMeasure_ne_top Eᶜ),
    toReal_barMeasure, toReal_barMeasure, toReal_barMeasure] at h

/-- Complementation formula $\bar{m}_{\mathbb{R}}(E^c) = \bar{m}_{\mathbb{R}}(\top) -
\bar{m}_{\mathbb{R}}(E)$ in $\mathbb{R}$. -/
theorem barMeasureReal_compl (E : PremeasureCompletion hΩ m) :
    Eᶜ.barMeasureReal = (⊤ : PremeasureCompletion hΩ m).barMeasureReal - E.barMeasureReal :=
  eq_sub_of_add_eq' (barMeasureReal_add_compl E)

/-- Distance–valuation identity in $\mathbb{R}$:
$\bar{d}(E, F) = \bar{m}_{\mathbb{R}}(E \triangle F)$. -/
theorem dist_eq_barMeasureReal_symmDiff (E F : PremeasureCompletion hΩ m) :
    dist E F = (E ∆ F).barMeasureReal := by
  refine Completion.induction_on₂ E F
    (isClosed_eq (Completion.continuous_dist continuous_fst continuous_snd)
      (continuous_barMeasureReal.comp continuous_symmDiff))
    fun A B ↦ by
      rw [Completion.dist_eq, PremeasureSet.dist_eq, ← coe_symmDiff (hΩ := hΩ) (m := m),
        barMeasureReal_coe, PremeasureSet.symmDiff_set]

/-- Extended distance–valuation identity in $\mathbb{R}_{\ge 0}^\infty$:
$\bar{d}^*(E, F) = \bar{m}(E \triangle F)$. -/
theorem edist_eq_barMeasure_symmDiff (E F : PremeasureCompletion hΩ m) :
    edist E F = (E ∆ F).barMeasure := by
  rw [edist_dist, dist_eq_barMeasureReal_symmDiff, barMeasure_def]

/-- Symmetric-difference splitting $\bar{m}(E \triangle F) = \bar{m}(E \setminus F) +
\bar{m}(F \setminus E)$. -/
theorem barMeasure_symmDiff_eq (E F : PremeasureCompletion hΩ m) :
    (E ∆ F).barMeasure = (E \ F).barMeasure + (F \ E).barMeasure := by
  rw [symmDiff_def, barMeasure_sup_of_disjoint disjoint_sdiff_sdiff]

/-- Symmetric-difference distance splitting $\bar{d}(E, F) = \bar{m}_{\mathbb{R}}(E \setminus F) +
\bar{m}_{\mathbb{R}}(F \setminus E)$. -/
theorem dist_eq_barMeasureReal_sdiff_add (E F : PremeasureCompletion hΩ m) :
    dist E F = (E \ F).barMeasureReal + (F \ E).barMeasureReal := by
  rw [dist_eq_barMeasureReal_symmDiff, ← toReal_barMeasure, barMeasure_symmDiff_eq,
    ENNReal.toReal_add (barMeasure_ne_top _) (barMeasure_ne_top _), toReal_barMeasure,
    toReal_barMeasure]

/-- $\bot \ne \top$ in `PaperLib.MeasureTheory.PremeasureCompletion hΩ m` if and only if
$m(X) \ne 0$. -/
theorem bot_ne_top_iff : (⊥ : PremeasureCompletion hΩ m) ≠ ⊤ ↔ m Set.univ ≠ 0 := by
  rw [ne_eq, eq_comm, ← barMeasure_eq_zero_iff, barMeasure_top]

/-- `PaperLib.MeasureTheory.PremeasureCompletion hΩ m` is nontrivial if and only if
$m(X) \ne 0$. -/
theorem nontrivial_iff : Nontrivial (PremeasureCompletion hΩ m) ↔ m Set.univ ≠ 0 :=
  ⟨fun _ ↦ bot_ne_top_iff.mp bot_ne_top, fun h ↦ ⟨⟨⊥, ⊤, bot_ne_top_iff.mpr h⟩⟩⟩

/-- `PaperLib.MeasureTheory.PremeasureCompletion hΩ m` is nontrivial if and only if some set in
$\Omega$ has nonzero content. -/
theorem nontrivial_iff_exists_ne_zero :
    Nontrivial (PremeasureCompletion hΩ m) ↔ ∃ A ∈ Ω, m A ≠ 0 := by
  rw [nontrivial_iff]
  refine ⟨fun h ↦ ⟨Set.univ, hΩ.univ_mem, h⟩, fun ⟨A, hA, hmA⟩ h0 ↦ hmA ?_⟩
  have hle : m A ≤ m Set.univ :=
    addContent_mono hΩ.isSetRing.isSetSemiring hA hΩ.univ_mem (subset_univ A)
  rwa [h0, nonpos_iff_eq_zero] at hle

/-- When $m(X) = 0$, `PaperLib.MeasureTheory.PremeasureCompletion hΩ m` collapses to a
subsingleton. -/
theorem subsingleton_of_univ_eq_zero (hm : m Set.univ = 0) :
    Subsingleton (PremeasureCompletion hΩ m) :=
  not_nontrivial_iff_subsingleton.mp (nontrivial_iff.not.mpr (not_not.mpr hm))

end Valuation

end PremeasureCompletion

/-! ### 3. Concrete Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: Lebesgue measure restricted to $[0, 1]$ yields a nontrivial
completion `PaperLib.MeasureTheory.PremeasureCompletion hΩ m` with total mass $\bar{m}(\top) = 1$
and strict chain $\bot < \iota([0, 1/2]) < \top$. -/
theorem exists_nontrivial_premeasureCompletion_real :
    let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
    let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
    let m : AddContent ℝ≥0∞ Ω :=
      Measure.toAddContent ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
    let E : PremeasureCompletion hΩ m :=
      (⟨Icc (0 : ℝ) (1 / 2), by simp [Ω]⟩ : PremeasureSet hΩ m)
    Nontrivial (PremeasureCompletion hΩ m) ∧
      (⊤ : PremeasureCompletion hΩ m).barMeasure = 1 ∧
      (⊥ : PremeasureCompletion hΩ m) < E ∧ E < ⊤ := by
  let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
  let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
  let m : AddContent ℝ≥0∞ Ω :=
    Measure.toAddContent ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
  let A : PremeasureSet hΩ m := ⟨Icc (0 : ℝ) (1 / 2), by simp [Ω]⟩
  let E : PremeasureCompletion hΩ m := (A : PremeasureCompletion hΩ m)
  have htop : (⊤ : PremeasureCompletion hΩ m).barMeasure = 1 := by
    rw [PremeasureCompletion.barMeasure_top]; simp [m, Ω]
  have hE_mass : E.barMeasure = 1 / 2 := by
    rw [show E = (A : PremeasureCompletion hΩ m) from rfl, PremeasureCompletion.barMeasure_coe]
    dsimp only [m, Ω, A]
    rw [Measure.toAddContent_apply, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))]
    simp
  have hnt : Nontrivial (PremeasureCompletion hΩ m) := by
    rw [PremeasureCompletion.nontrivial_iff,
      ← PremeasureCompletion.barMeasure_top (hΩ := hΩ), htop]
    exact one_ne_zero
  have hbot_lt : (⊥ : PremeasureCompletion hΩ m) < E := by
    refine bot_le.lt_of_ne fun h ↦ ?_
    have h0 : E.barMeasure = 0 := by rw [← h, PremeasureCompletion.barMeasure_bot]
    rw [hE_mass] at h0; norm_num at h0
  have hlt_top : E < ⊤ := by
    refine le_top.lt_of_ne fun h ↦ ?_
    have h1 : E.barMeasure = 1 := by rw [h, htop]
    rw [hE_mass] at h1; norm_num at h1
  exact ⟨hnt, htop, hbot_lt, hlt_top⟩

/-- Boundary witness on `ℝ`: the zero measure yields a trivial subsingleton completion. -/
theorem exists_subsingleton_premeasureCompletion_real :
    let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
    let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
    let m : AddContent ℝ≥0∞ Ω := Measure.toAddContent (0 : Measure ℝ)
    Subsingleton (PremeasureCompletion hΩ m) := by
  refine PremeasureCompletion.subsingleton_of_univ_eq_zero ?_
  rw [Measure.toAddContent_apply]
  simp

end Witnesses

end PaperLib.MeasureTheory
