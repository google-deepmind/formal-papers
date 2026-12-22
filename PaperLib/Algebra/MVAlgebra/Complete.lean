module

public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.MVAlgebra.Hyperarchimedean
public import PaperLib.Algebra.MVAlgebra.Ideal
public import PaperLib.Order.BooleanAlgebra.Atomic
public import Mathlib.Order.Atoms
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.CompleteLatticeIntervals

import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Order.CompactlyGenerated

/-!
# Complete MV-Algebras, Infinite Distributivity, Boolean Skeletons, and Chain Classification

This module develops the complete-lattice theory of Chang MV-algebras (`MVAlgebra`):

1. **Complete MV-algebras (`MVAlgebra.IsMVFrame`) and infinite distributivity**: compatibility
   between `[MVAlgebra A]` and `[CompleteLattice A]`, De Morgan duality
   `sSup S = mvNeg (sInf (mvNeg '' S))`, the Chang–D'Ottaviano–Mundici infinite distributivity
   laws `a ⊓ sSup S = ⨆ s ∈ S, a ⊓ s` and `a ⊔ sInf S = ⨅ s ∈ S, a ⊔ s`, frame and complete
   distributive lattice realizations (`IsMVFrame.frame`, `IsMVFrame.completeDistribLattice`),
   Archimedean completeness (`IsMVFrame.isArchimedeanMV`), and canonical instances on products,
   indexed products, intervals `Set.Icc (0 : G) u`, and complete Boolean algebras.
2. **Complete MV-subalgebras, pseudocomplementation, and the complete Boolean skeleton**:
   `MVSubalgebra.IsCompleteSubalgebra`, the pseudocomplement `IsMVFrame.pseudocompl`, its Boolean
   closure and double-pseudocomplement laws, the diamond-free
   `CompleteBooleanAlgebra (MVAlgebra.booleanSkeletonSubalgebra A)` instance whose joins and meets
   agree with those of `A`, and `MVAlgebra.BooleanSkeleton.completeBooleanAlgebra` extending
   `MVAlgebra.BooleanSkeleton.instBooleanAlgebra`.
3. **Principal lower intervals, atomistic product decomposition, and complete MV-chain
   dichotomy**: `CompleteLattice` and `IsMVFrame` structures on `MVAlgebra.Interval A a`, the
   isomorphism `MVEquiv.piIntervalOfIsAtomistic` when `booleanSkeletonSubalgebra A` is atomistic,
   the dichotomy classifying every complete MV-chain up to `MVEquiv` as either a finite Łukasiewicz
   chain `Set.Icc (0 : ℤ) (N + 1)` or `unitInterval`, and the complete atomistic product theorem.
4. **Concrete completeness and non-completeness witnesses**: positive and negative witnesses on
   `unitInterval`, `Set.Icc (0 : ℤ) 2`, and `ChangChain`.

## Main declarations

- `MVAlgebra.IsMVFrame`, `MVAlgebra.isMVFrame_iff`, `MVAlgebra.IsMVFrame.inf_sSup_eq`,
  `MVAlgebra.IsMVFrame.sup_sInf_eq`, `MVAlgebra.IsMVFrame.mvAdd_sSup_of_nonempty`,
  `MVAlgebra.IsMVFrame.mvMul_sSup`, `MVAlgebra.IsMVFrame.frame`,
  `MVAlgebra.IsMVFrame.completeDistribLattice`, `MVAlgebra.IsMVFrame.isArchimedeanMV`.
- `MVSubalgebra.IsCompleteSubalgebra`, `MVSubalgebra.IsCompleteSubalgebra.completeLattice`,
  `MVSubalgebra.IsCompleteSubalgebra.isMVFrame`.
- `MVAlgebra.IsMVFrame.pseudocompl`, `MVAlgebra.IsMVFrame.isBoolean_pseudocompl`,
  `MVAlgebra.IsMVFrame.le_pseudocompl_pseudocompl`,
  `MVAlgebra.IsMVFrame.pseudocompl_pseudocompl_mono`,
  `MVAlgebra.instCompleteBooleanAlgebraBooleanSkeletonSubalgebra`,
  `MVAlgebra.BooleanSkeleton.completeBooleanAlgebra`.
- `MVAlgebra.Interval.instCompleteLattice`, `MVAlgebra.Interval.instIsMVFrame`,
  `MVAlgebra.Interval.isMVChain_of_isAtom_booleanSkeleton`,
  `MVEquiv.piIntervalOfIsAtomistic`, `MVEquiv.piCongrRight`, `MVEquiv.piCongr`, `MVEquiv.orderIso`,
  `MVAlgebra.IsMVFrame.exists_mvEquiv_icc_or_unitInterval_of_isMVChain`,
  `MVAlgebra.IsMVFrame.exists_mvEquiv_pi_icc_or_unitInterval_of_isAtomistic`.

## References

* Jean B. Nganou, *MV-frames*, arXiv:2405.03604 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

/-! ### Section 1: Complete MV-Algebras and Infinite Distributivity -/

namespace MVAlgebra

/-- Compatibility predicate stating that a complete lattice `A` equipped with an `MVAlgebra`
structure has its complete-lattice order equal to the intrinsic MV-order `mvLe`. -/
class IsMVFrame (A : Type*) [MVAlgebra A] [CompleteLattice A] : Prop where
  /-- The lattice order `≤` agrees with the intrinsic MV-algebra order `mvLe`. -/
  le_iff_mvLe : ∀ x y : A, x ≤ y ↔ MVAlgebra.mvLe x y

/-- Unfolding characterization of `MVAlgebra.IsMVFrame`. -/
theorem isMVFrame_iff (A : Type*) [MVAlgebra A] [CompleteLattice A] :
    IsMVFrame A ↔ ∀ x y : A, x ≤ y ↔ mvLe x y :=
  ⟨fun h ↦ h.le_iff_mvLe, fun h ↦ ⟨h⟩⟩

section BasicOrder
variable {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]

/-- In a complete MV-algebra, `x ≤ y` holds if and only if `mvLe x y`. -/
theorem IsMVFrame.le_iff {x y : A} : x ≤ y ↔ mvLe x y :=
  IsMVFrame.le_iff_mvLe x y

/-- In a complete MV-algebra, `⊥` coincides with `mvZero`. -/
theorem IsMVFrame.bot_eq_mvZero : (⊥ : A) = mvZero :=
  (le_antisymm (IsMVFrame.le_iff.mpr (zero_mvLe _)) bot_le).symm

/-- In a complete MV-algebra, `⊤` coincides with `mvOne`. -/
theorem IsMVFrame.top_eq_mvOne : (⊤ : A) = mvOne :=
  le_antisymm (IsMVFrame.le_iff.mpr (mvLe_one (⊤ : A))) le_top

/-- In a complete MV-algebra, binary meet `⊓` coincides with `mvInf`. -/
theorem IsMVFrame.inf_eq_mvInf (x y : A) : x ⊓ y = mvInf x y :=
  le_antisymm
    (IsMVFrame.le_iff.mpr (le_mvInf (IsMVFrame.le_iff.mp inf_le_left)
      (IsMVFrame.le_iff.mp inf_le_right)))
    (le_inf (IsMVFrame.le_iff.mpr (mvInf_le_left x y))
      (IsMVFrame.le_iff.mpr (mvInf_le_right x y)))

/-- In a complete MV-algebra, binary join `⊔` coincides with `mvSup`. -/
theorem IsMVFrame.sup_eq_mvSup (x y : A) : x ⊔ y = mvSup x y :=
  le_antisymm
    (sup_le (IsMVFrame.le_iff.mpr (mvLe_mvSup_left x y))
      (IsMVFrame.le_iff.mpr (mvLe_mvSup_right x y)))
    (IsMVFrame.le_iff.mpr (mvSup_le (IsMVFrame.le_iff.mp le_sup_left)
      (IsMVFrame.le_iff.mp le_sup_right)))

/-- Antitonicity of `mvNeg` with respect to the complete lattice order. -/
theorem IsMVFrame.mvNeg_le_mvNeg_iff {x y : A} : mvNeg x ≤ mvNeg y ↔ y ≤ x := by
  rw [IsMVFrame.le_iff, IsMVFrame.le_iff, mvNeg_mvLe_mvNeg_iff]

/-- De Morgan expression of `sSup S` via `sInf` in a complete MV-algebra. -/
theorem IsMVFrame.sSup_eq_mvNeg_sInf_mvNeg (S : Set A) :
    sSup S = mvNeg (sInf (mvNeg '' S)) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le fun x hx ↦ ?_
    rw [← mvNeg_neg x, IsMVFrame.mvNeg_le_mvNeg_iff]
    exact sInf_le ⟨x, hx, rfl⟩
  · have hle : mvNeg (sSup S) ≤ sInf (mvNeg '' S) := by
      refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      exact IsMVFrame.mvNeg_le_mvNeg_iff.mpr (le_sSup hx)
    simpa [mvNeg_neg] using IsMVFrame.mvNeg_le_mvNeg_iff.mpr hle

/-- De Morgan expression of `sInf S` via `sSup` in a complete MV-algebra. -/
theorem IsMVFrame.sInf_eq_mvNeg_sSup_mvNeg (S : Set A) :
    sInf S = mvNeg (sSup (mvNeg '' S)) := by
  have h := congrArg mvNeg (IsMVFrame.sSup_eq_mvNeg_sInf_mvNeg (mvNeg '' S))
  rw [mvNeg_neg, Set.image_image] at h
  have himg : (fun x ↦ mvNeg (mvNeg x)) '' S = S := by ext x; simp [mvNeg_neg]
  rw [himg] at h
  exact h.symm

end BasicOrder

section InfiniteDistributivity
variable {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]

private lemma mvSub_mem_of_disj {t s v : A} (hts : t ≤ s) (hvs : v ≤ s) (htv : t ⊓ v = ⊥) :
    t ≤ mvSub s v := by
  rw [IsMVFrame.inf_eq_mvInf, IsMVFrame.bot_eq_mvZero] at htv
  have hmul : mvMul v t = mvZero := by
    rw [mvMul_comm]; exact mvMul_eq_zero_of_mvInf_eq_zero htv
  have hadd : mvAdd v t = mvSup v t := by
    rw [mvAdd_comm, mvSup_comm]; exact mvAdd_eq_mvSup_of_mvInf_eq_zero htv
  have hle : mvAdd v t ≤ s := by
    rw [hadd, ← IsMVFrame.sup_eq_mvSup]
    exact sup_le hvs hts
  rw [IsMVFrame.le_iff] at hle ⊢
  refine mvLe_trans ?_ (mvSub_mono hle (mvLe_refl v))
  rw [IsPartialAddDefined.mvSub_mvAdd_self (x := v) (y := t) hmul]
  exact mvLe_refl t

private lemma inf_sSup_eq_bot_of_forall {a : A} {T : Set A} (hT : ∀ t ∈ T, a ⊓ t = ⊥) :
    a ⊓ sSup T = ⊥ := by
  let s := sSup T
  let v := a ⊓ s
  have hvs : v ≤ s := inf_le_right
  have ht_sub : ∀ t ∈ T, t ≤ mvSub s v := fun t ht ↦ by
    refine mvSub_mem_of_disj (le_sSup ht) hvs ?_
    calc t ⊓ v = (a ⊓ t) ⊓ s := by simp only [v]; ac_rfl
      _ = ⊥ ⊓ s := by rw [hT t ht]
      _ = ⊥ := bot_inf_eq s
  have hsub_eq : mvSub s v = s :=
    le_antisymm (IsMVFrame.le_iff.mpr (mvSub_le_self s v)) (sSup_le ht_sub)
  have hneg : mvNeg s = mvAdd (mvNeg s) v := by
    have h := congrArg mvNeg hsub_eq
    simpa [mvSub_def, mvNeg_mvMul, mvNeg_neg] using h.symm
  have hpad1 : IsPartialAddDefined (mvNeg s) v :=
    isPartialAddDefined_iff_mvLe_mvNeg.mpr (by
      rw [← IsMVFrame.le_iff, IsMVFrame.mvNeg_le_mvNeg_iff]; exact hvs)
  have hpad0 : IsPartialAddDefined (mvNeg s) mvZero := isPartialAddDefined_zero_right _
  have hv0 : v = mvZero :=
    hpad1.cancel_left hpad0 (hneg.symm.trans (mvAdd_zero (mvNeg s)).symm)
  exact hv0.trans IsMVFrame.bot_eq_mvZero.symm

private lemma mvSub_sSup_eq (S : Set A) (u : A) :
    mvSub (sSup S) u = ⨆ s ∈ S, mvSub s u := by
  have hle_iff (y : A) : (⨆ s ∈ S, mvSub s u) ≤ y ↔ mvSub (sSup S) u ≤ y := by
    simp_rw [iSup_le_iff, IsMVFrame.le_iff, mvSub_le_iff, ← IsMVFrame.le_iff, sSup_le_iff]
  exact le_antisymm ((hle_iff _).mp le_rfl) ((hle_iff _).mpr le_rfl)

/-- **Infinite meet–join distributivity** in any complete MV-algebra:
`a ⊓ sSup S = ⨆ s ∈ S, a ⊓ s`. -/
theorem IsMVFrame.inf_sSup_eq (a : A) (S : Set A) :
    a ⊓ sSup S = ⨆ s ∈ S, a ⊓ s := by
  let u := ⨆ s ∈ S, a ⊓ s
  refine le_antisymm ?_ (iSup₂_le fun s hs ↦ inf_le_inf_left a (le_sSup hs))
  rw [IsMVFrame.le_iff, mvLe_iff_mvSub_eq_zero, ← IsMVFrame.bot_eq_mvZero]
  have hsplit : mvSub (a ⊓ sSup S) u = (mvSub a u) ⊓ (mvSub (sSup S) u) := by
    rw [IsMVFrame.inf_eq_mvInf, IsMVFrame.inf_eq_mvInf, mvSub_def, mvSub_def, mvSub_def,
      mvInf_mvMul]
  rw [hsplit, mvSub_sSup_eq]
  have hT : ∀ t ∈ Set.range (fun s : S ↦ mvSub s.val u), (mvSub a u) ⊓ t = ⊥ := by
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    dsimp only
    rw [IsMVFrame.inf_eq_mvInf, mvSub_def, mvSub_def, ← mvInf_mvMul, ← IsMVFrame.inf_eq_mvInf,
      ← mvSub_def, IsMVFrame.bot_eq_mvZero, ← mvLe_iff_mvSub_eq_zero, ← IsMVFrame.le_iff]
    exact le_iSup₂ (f := fun s _ ↦ a ⊓ s) s hs
  have hsup : (⨆ s ∈ S, mvSub s u) = sSup (Set.range (fun s : S ↦ mvSub s.val u)) := by
    simp only [sSup_range, iSup_subtype]
  rw [hsup]
  exact inf_sSup_eq_bot_of_forall hT

/-- **Infinite join–meet distributivity** in any complete MV-algebra:
`a ⊔ sInf S = ⨅ s ∈ S, a ⊔ s`. -/
theorem IsMVFrame.sup_sInf_eq (a : A) (S : Set A) :
    a ⊔ sInf S = ⨅ s ∈ S, a ⊔ s := by
  have h := congrArg mvNeg (IsMVFrame.inf_sSup_eq (mvNeg a) (mvNeg '' S))
  rw [IsMVFrame.inf_eq_mvInf, mvNeg_mvInf, mvNeg_neg, ← IsMVFrame.sup_eq_mvSup,
    ← IsMVFrame.sInf_eq_mvNeg_sSup_mvNeg] at h
  refine h.trans (le_antisymm ?_ ?_)
  · refine le_iInf₂ fun s hs ↦ ?_
    rw [← mvNeg_neg (a ⊔ s), IsMVFrame.mvNeg_le_mvNeg_iff]
    refine le_iSup₂_of_le (mvNeg s) ⟨s, hs, rfl⟩ ?_
    rw [IsMVFrame.inf_eq_mvInf, ← mvNeg_mvSup, ← IsMVFrame.sup_eq_mvSup]
  · rw [← mvNeg_neg (⨅ s ∈ S, a ⊔ s), IsMVFrame.mvNeg_le_mvNeg_iff]
    refine iSup₂_le ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [IsMVFrame.inf_eq_mvInf, ← mvNeg_mvSup, ← IsMVFrame.sup_eq_mvSup,
      IsMVFrame.mvNeg_le_mvNeg_iff]
    exact iInf₂_le s hs

/-- Distributivity of `mvMul` over arbitrary joins `sSup S`. -/
theorem IsMVFrame.mvMul_sSup (a : A) (S : Set A) :
    mvMul a (sSup S) = ⨆ s ∈ S, mvMul a s := by
  have hle_iff (y : A) : (⨆ s ∈ S, mvMul a s) ≤ y ↔ mvMul a (sSup S) ≤ y := by
    simp_rw [iSup_le_iff, IsMVFrame.le_iff, mvLe_mvMul_iff_mvLe_mvImp, ← IsMVFrame.le_iff,
      sSup_le_iff]
  exact le_antisymm ((hle_iff _).mp le_rfl) ((hle_iff _).mpr le_rfl)

/-- Distributivity of `mvAdd` over nonempty arbitrary joins `sSup S`. -/
theorem IsMVFrame.mvAdd_sSup_of_nonempty (a : A) {S : Set A} (hS : S.Nonempty) :
    mvAdd a (sSup S) = ⨆ s ∈ S, mvAdd a s := by
  let u := ⨆ s ∈ S, mvAdd a s
  refine le_antisymm ?_ (iSup₂_le fun s hs ↦ IsMVFrame.le_iff.mpr
    (mvAdd_mono (mvLe_refl a) (IsMVFrame.le_iff.mp (le_sSup hs))))
  obtain ⟨s₀, hs₀⟩ := hS
  have hau : a ≤ u :=
    (IsMVFrame.le_iff.mpr (mvLe_mvAdd_left a s₀)).trans
      (le_iSup₂ (f := fun s _ ↦ mvAdd a s) s₀ hs₀)
  have hsub_eq (s : A) : mvSub (mvAdd a s) a = s ⊓ mvNeg a := by
    calc mvSub (mvAdd a s) a
        = mvMul (mvNeg a) (mvAdd (mvNeg (mvNeg a)) s) := by
            rw [mvSub_def, mvMul_comm, mvNeg_neg]
      _ = mvMul (mvNeg a) (mvImp (mvNeg a) s) := by rw [mvImp_def]
      _ = mvInf (mvNeg a) s := (mvInf_eq_mvMul_mvImp (mvNeg a) s).symm
      _ = s ⊓ mvNeg a := by rw [mvInf_comm, ← IsMVFrame.inf_eq_mvInf]
  have hinf_le : sSup S ⊓ mvNeg a ≤ mvSub u a := by
    rw [inf_comm, IsMVFrame.inf_sSup_eq]
    refine iSup₂_le fun s hs ↦ ?_
    rw [inf_comm, ← hsub_eq s, IsMVFrame.le_iff]
    exact mvSub_mono
      (IsMVFrame.le_iff.mp (le_iSup₂ (f := fun s _ ↦ mvAdd a s) s hs)) (mvLe_refl a)
  rw [← hsub_eq (sSup S)] at hinf_le
  have hadd_le := mvAdd_mono (mvLe_refl a) (IsMVFrame.le_iff.mp hinf_le)
  rw [mvAdd_mvSub_of_mvLe (mvLe_mvAdd_left a (sSup S)),
    mvAdd_mvSub_of_mvLe (IsMVFrame.le_iff.mp hau)] at hadd_le
  exact IsMVFrame.le_iff.mpr hadd_le

end InfiniteDistributivity

/-- Frame structure `Order.Frame A` induced by `MVAlgebra.IsMVFrame A`. -/
@[expose, instance_reducible]
noncomputable def IsMVFrame.frame (A : Type*) [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] :
    Order.Frame A :=
  Order.Frame.ofMinimalAxioms ⟨fun a S ↦ (IsMVFrame.inf_sSup_eq a S).le⟩

/-- Complete distributive lattice structure induced by `MVAlgebra.IsMVFrame A`. -/
@[expose, instance_reducible]
noncomputable def IsMVFrame.completeDistribLattice (A : Type*) [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] : CompleteDistribLattice A :=
  CompleteDistribLattice.ofMinimalAxioms
    ⟨⟨fun a S ↦ (IsMVFrame.inf_sSup_eq a S).le⟩, ⟨fun a S ↦ (IsMVFrame.sup_sInf_eq a S).ge⟩⟩

/-- Every complete MV-algebra is Archimedean. -/
theorem IsMVFrame.isArchimedeanMV (A : Type*) [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] :
    IsArchimedeanMV A := by
  intro x hx
  rw [isInfinitesimal_iff_forall_mvNSMul_le_mvNeg] at hx
  let S : Set A := Set.range (fun n : ℕ ↦ mvNSMul n x)
  let s : A := sSup S
  have hs_ne : S.Nonempty := ⟨mvZero, 0, mvNSMul_zero x⟩
  have hxs_le : s ≤ mvNeg x := sSup_le fun _ ⟨n, hn⟩ ↦ hn ▸ IsMVFrame.le_iff.mpr (hx n)
  have hpad_s : IsPartialAddDefined s x :=
    isPartialAddDefined_iff_mvLe_mvNeg.mpr (IsMVFrame.le_iff.mp hxs_le)
  have hpad_0 : IsPartialAddDefined s mvZero := isPartialAddDefined_zero_right s
  have hadd_eq : mvAdd s x = s := by
    rw [mvAdd_comm, IsMVFrame.mvAdd_sSup_of_nonempty x hs_ne]
    refine le_antisymm (iSup₂_le ?_) ?_
    · rintro _ ⟨n, rfl⟩
      rw [mvAdd_comm, ← mvNSMul_succ]
      exact le_sSup ⟨n + 1, rfl⟩
    · refine sSup_le ?_
      rintro _ ⟨n, rfl⟩
      exact (IsMVFrame.le_iff.mpr (mvLe_mvAdd_right x (mvNSMul n x))).trans
        (le_iSup₂ (f := fun t _ ↦ mvAdd x t) (mvNSMul n x) ⟨n, rfl⟩)
  exact hpad_s.cancel_left hpad_0 (hadd_eq.trans (mvAdd_zero s).symm)

section CanonicalInstances

/-- Binary product of complete MV-algebras is a complete MV-algebra. -/
instance Prod.instIsMVFrame {A B : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    [MVAlgebra B] [CompleteLattice B] [IsMVFrame B] : IsMVFrame (A × B) where
  le_iff_mvLe p q := by
    rw [Prod.le_def, mvLe_prod_iff, IsMVFrame.le_iff, IsMVFrame.le_iff]

/-- Arbitrary product of complete MV-algebras is a complete MV-algebra. -/
instance Pi.instIsMVFrame {ι : Type*} {F : ι → Type*} [∀ i, MVAlgebra (F i)]
    [∀ i, CompleteLattice (F i)] [∀ i, IsMVFrame (F i)] : IsMVFrame (∀ i, F i) where
  le_iff_mvLe f g := by
    rw [Pi.le_def, mvLe_pi_iff]
    exact forall_congr' fun i ↦ IsMVFrame.le_iff

/-- Interval MV-algebra `Set.Icc (0 : G) u` of a conditionally complete abelian `ℓ`-group is a
complete MV-algebra. -/
instance IsMVFrame.icc {G : Type*} [AddCommGroup G] [ConditionallyCompleteLattice G]
    [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)] : IsMVFrame (Set.Icc (0 : G) u) where
  le_iff_mvLe _ _ := mvLe_icc_iff.symm

/-- Any complete Boolean algebra viewed via `MVAlgebra.ofBooleanAlgebra` is a complete
MV-algebra. -/
theorem IsMVFrame.ofBooleanAlgebra (B : Type*) [CompleteBooleanAlgebra B] :
    @IsMVFrame B (MVAlgebra.ofBooleanAlgebra B) inferInstance := by
  let _ : MVAlgebra B := MVAlgebra.ofBooleanAlgebra B
  refine ⟨fun x y ↦ ?_⟩
  rw [mvLe_def, ofBooleanAlgebra_mvAdd, ofBooleanAlgebra_mvNeg, mvOne_def,
    ofBooleanAlgebra_mvNeg, ofBooleanAlgebra_mvZero, compl_bot, sup_comm, ← himp_eq,
    himp_eq_top_iff]

end CanonicalInstances

end MVAlgebra

namespace MVEquiv

/-- Order isomorphism `A ≃o B` induced by an MV-isomorphism `MVEquiv A B` between complete
MV-algebras. -/
@[expose] def orderIso {A B : Type*} [MVAlgebra A] [CompleteLattice A] [MVAlgebra.IsMVFrame A]
    [MVAlgebra B] [CompleteLattice B] [MVAlgebra.IsMVFrame B] (e : MVEquiv A B) : A ≃o B where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    change e x ≤ e y ↔ x ≤ y
    rw [MVAlgebra.IsMVFrame.le_iff, MVAlgebra.IsMVFrame.le_iff, e.map_mvLe_iff]

@[simp, grind =] theorem orderIso_apply {A B : Type*} [MVAlgebra A]
    [CompleteLattice A] [MVAlgebra.IsMVFrame A] [MVAlgebra B] [CompleteLattice B]
    [MVAlgebra.IsMVFrame B] (e : MVEquiv A B) (x : A) : e.orderIso x = e x := rfl

@[simp, grind =] theorem orderIso_symm_apply {A B : Type*} [MVAlgebra A]
    [CompleteLattice A] [MVAlgebra.IsMVFrame A] [MVAlgebra B] [CompleteLattice B]
    [MVAlgebra.IsMVFrame B] (e : MVEquiv A B) (y : B) : e.orderIso.symm y = e.symm y := rfl

/-- Indexed product congruence for MV-isomorphisms. -/
@[expose] def piCongrRight {ι : Type*} {F₁ F₂ : ι → Type*}
    [∀ i, MVAlgebra (F₁ i)] [∀ i, MVAlgebra (F₂ i)] (e : ∀ i, MVEquiv (F₁ i) (F₂ i)) :
    MVEquiv (∀ i, F₁ i) (∀ i, F₂ i) where
  toEquiv := Equiv.piCongrRight fun i ↦ (e i).toEquiv
  map_mvZero' := funext fun i ↦ (e i).map_mvZero
  map_mvNeg' f := funext fun i ↦ (e i).map_mvNeg (f i)
  map_mvAdd' f g := funext fun i ↦ (e i).map_mvAdd (f i) (g i)

@[simp, grind =] theorem piCongrRight_apply {ι : Type*} {F₁ F₂ : ι → Type*}
    [∀ i, MVAlgebra (F₁ i)] [∀ i, MVAlgebra (F₂ i)] (e : ∀ i, MVEquiv (F₁ i) (F₂ i))
    (f : ∀ i, F₁ i) (i : ι) : piCongrRight e f i = e i (f i) := rfl

@[simp, grind =] theorem piCongrRight_symm_apply {ι : Type*} {F₁ F₂ : ι → Type*}
    [∀ i, MVAlgebra (F₁ i)] [∀ i, MVAlgebra (F₂ i)] (e : ∀ i, MVEquiv (F₁ i) (F₂ i))
    (g : ∀ i, F₂ i) (i : ι) : (piCongrRight e).symm g i = (e i).symm (g i) := rfl

/-- Product congruence across an index bijection `σ : ι₁ ≃ ι₂` and fiber MV-isomorphisms. -/
@[expose] def piCongr {ι₁ ι₂ : Type*} {F₁ : ι₁ → Type*} {F₂ : ι₂ → Type*}
    [∀ i, MVAlgebra (F₁ i)] [∀ j, MVAlgebra (F₂ j)] (σ : ι₁ ≃ ι₂)
    (e : ∀ i, MVEquiv (F₁ i) (F₂ (σ i))) : MVEquiv (∀ i, F₁ i) (∀ j, F₂ j) where
  toEquiv := Equiv.piCongr σ fun i ↦ (e i).toEquiv
  map_mvZero' := funext fun j ↦ by
    obtain ⟨i, rfl⟩ := σ.surjective j
    simp [Equiv.piCongr_apply_apply]
  map_mvNeg' f := funext fun j ↦ by
    obtain ⟨i, rfl⟩ := σ.surjective j
    simp [Equiv.piCongr_apply_apply]
  map_mvAdd' f g := funext fun j ↦ by
    obtain ⟨i, rfl⟩ := σ.surjective j
    simp [Equiv.piCongr_apply_apply]

@[simp, grind =] theorem piCongr_apply_apply {ι₁ ι₂ : Type*} {F₁ : ι₁ → Type*} {F₂ : ι₂ → Type*}
    [∀ i, MVAlgebra (F₁ i)] [∀ j, MVAlgebra (F₂ j)] (σ : ι₁ ≃ ι₂)
    (e : ∀ i, MVEquiv (F₁ i) (F₂ (σ i))) (f : ∀ i, F₁ i) (i : ι₁) :
    piCongr σ e f (σ i) = e i (f i) := by
  change (Equiv.piCongr σ fun i ↦ (e i).toEquiv) f (σ i) = e i (f i)
  exact Equiv.piCongr_apply_apply σ (fun i ↦ (e i).toEquiv) f i

@[simp, grind =] theorem piCongr_symm_apply {ι₁ ι₂ : Type*} {F₁ : ι₁ → Type*}
    {F₂ : ι₂ → Type*} [∀ i, MVAlgebra (F₁ i)] [∀ j, MVAlgebra (F₂ j)] (σ : ι₁ ≃ ι₂)
    (e : ∀ i, MVEquiv (F₁ i) (F₂ (σ i))) (g : ∀ j, F₂ j) (i : ι₁) :
    (piCongr σ e).symm g i = (e i).symm (g (σ i)) := by
  change (Equiv.piCongr σ fun i ↦ (e i).toEquiv).symm g i = (e i).symm (g (σ i))
  rw [Equiv.piCongr_symm_apply]
  rfl

end MVEquiv

/-! ### Section 2: Complete MV-Subalgebras -/

namespace MVSubalgebra

section CompleteSubalgebra
variable {A : Type*} [MVAlgebra A] [CompleteLattice A]

/-- A sub-MV-algebra `S : MVSubalgebra A` is a *complete MV-subalgebra* if it is closed under
arbitrary suprema of `A` (equivalently, under arbitrary infima of `A`). -/
@[expose] def IsCompleteSubalgebra (S : MVSubalgebra A) : Prop :=
  ∀ T : Set A, T ⊆ S → sSup T ∈ S

theorem isCompleteSubalgebra_def (S : MVSubalgebra A) :
    S.IsCompleteSubalgebra = (∀ T : Set A, T ⊆ S → sSup T ∈ S) := rfl

variable [MVAlgebra.IsMVFrame A]

/-- A sub-MV-algebra `S` is complete iff it is closed under arbitrary infima of `A`. -/
theorem isCompleteSubalgebra_iff_sInf (S : MVSubalgebra A) :
    S.IsCompleteSubalgebra ↔ ∀ T : Set A, T ⊆ S → sInf T ∈ S := by
  refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · rw [MVAlgebra.IsMVFrame.sInf_eq_mvNeg_sSup_mvNeg]
    exact S.mvNeg_mem
      (h (MVAlgebra.mvNeg '' T) (by rintro _ ⟨x, hx, rfl⟩; exact S.mvNeg_mem (hT hx)))
  · rw [MVAlgebra.IsMVFrame.sSup_eq_mvNeg_sInf_mvNeg]
    exact S.mvNeg_mem
      (h (MVAlgebra.mvNeg '' T) (by rintro _ ⟨x, hx, rfl⟩; exact S.mvNeg_mem (hT hx)))

/-- Complete lattice structure on a complete MV-subalgebra `S`, with joins and meets computed in
`A`. -/
@[expose, instance_reducible]
noncomputable def IsCompleteSubalgebra.completeLattice {S : MVSubalgebra A}
    (hS : S.IsCompleteSubalgebra) : CompleteLattice S where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  lt x y := x.val < y.val
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := MVAlgebra.mvSup x y
  le_sup_left x y := MVAlgebra.IsMVFrame.le_iff.mpr (MVAlgebra.mvLe_mvSup_left x.val y.val)
  le_sup_right x y := MVAlgebra.IsMVFrame.le_iff.mpr (MVAlgebra.mvLe_mvSup_right x.val y.val)
  sup_le _ _ _ h1 h2 := MVAlgebra.IsMVFrame.le_iff.mpr
    (MVAlgebra.mvSup_le (MVAlgebra.IsMVFrame.le_iff.mp h1) (MVAlgebra.IsMVFrame.le_iff.mp h2))
  inf x y := MVAlgebra.mvInf x y
  inf_le_left x y := MVAlgebra.IsMVFrame.le_iff.mpr (MVAlgebra.mvInf_le_left x.val y.val)
  inf_le_right x y := MVAlgebra.IsMVFrame.le_iff.mpr (MVAlgebra.mvInf_le_right x.val y.val)
  le_inf _ _ _ h1 h2 := MVAlgebra.IsMVFrame.le_iff.mpr
    (MVAlgebra.le_mvInf (MVAlgebra.IsMVFrame.le_iff.mp h1) (MVAlgebra.IsMVFrame.le_iff.mp h2))
  top := MVAlgebra.mvOne
  bot := MVAlgebra.mvZero
  le_top x := MVAlgebra.IsMVFrame.le_iff.mpr (MVAlgebra.mvLe_one x.val)
  bot_le x := MVAlgebra.IsMVFrame.le_iff.mpr (MVAlgebra.zero_mvLe x.val)
  sSup T := ⟨sSup (Subtype.val '' T), hS _ (by rintro _ ⟨x, _, rfl⟩; exact x.property)⟩
  sInf T := ⟨sInf (Subtype.val '' T), (S.isCompleteSubalgebra_iff_sInf.mp hS) _
    (by rintro _ ⟨x, _, rfl⟩; exact x.property)⟩
  isLUB_sSup _ := ⟨fun x hx ↦ le_sSup ⟨x, hx, rfl⟩,
    fun _ hy ↦ sSup_le fun _ ⟨_, hx, hx'⟩ ↦ hx' ▸ hy hx⟩
  isGLB_sInf _ := ⟨fun x hx ↦ sInf_le ⟨x, hx, rfl⟩,
    fun _ hy ↦ le_sInf fun _ ⟨_, hx, hx'⟩ ↦ hx' ▸ hy hx⟩

/-- A complete MV-subalgebra `S` is a complete MV-algebra (`IsMVFrame`). -/
theorem IsCompleteSubalgebra.isMVFrame {S : MVSubalgebra A}
    (hS : S.IsCompleteSubalgebra) :
    @MVAlgebra.IsMVFrame S _ hS.completeLattice :=
  @MVAlgebra.IsMVFrame.mk S _ hS.completeLattice fun x y ↦ by
    change x.val ≤ y.val ↔ MVAlgebra.mvLe x y
    rw [MVAlgebra.IsMVFrame.le_iff, MVAlgebra.mvLe_def, MVAlgebra.mvLe_def, Subtype.ext_iff]
    rfl

end CompleteSubalgebra

end MVSubalgebra

namespace MVAlgebra

/-! ### Section 3: Pseudocomplementation and Complete Boolean Skeleton -/

section PseudocomplAndBoolean
variable {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]

/-- Frame pseudocomplement `z* := sSup {x : A | x ⊓ z = ⊥}` in a complete MV-algebra. -/
@[expose] noncomputable def IsMVFrame.pseudocompl (z : A) : A := sSup {x : A | x ⊓ z = ⊥}

omit [MVAlgebra A] [IsMVFrame A] in
/-- Unfolding equation for `IsMVFrame.pseudocompl`. -/
theorem IsMVFrame.pseudocompl_def (z : A) :
    IsMVFrame.pseudocompl z = sSup {x : A | x ⊓ z = ⊥} := rfl

/-- `pseudocompl z ⊓ z = ⊥`. -/
@[simp, grind =] theorem IsMVFrame.pseudocompl_inf_self (z : A) :
    IsMVFrame.pseudocompl z ⊓ z = ⊥ := by
  rw [IsMVFrame.pseudocompl_def, inf_comm, IsMVFrame.inf_sSup_eq]
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) bot_le
  rw [inf_comm, hx]

/-- Galois characterization of pseudocomplementation: `x ≤ pseudocompl z ↔ x ⊓ z = ⊥`. -/
@[simp, grind =] theorem IsMVFrame.le_pseudocompl_iff {x z : A} :
    x ≤ IsMVFrame.pseudocompl z ↔ x ⊓ z = ⊥ :=
  ⟨fun h ↦ le_antisymm ((inf_le_inf_right z h).trans (IsMVFrame.pseudocompl_inf_self z).le) bot_le,
   fun h ↦ le_sSup h⟩

/-- `pseudocompl z` coincides with the Heyting negation `zᶜ` in `IsMVFrame.frame A`. -/
theorem IsMVFrame.pseudocompl_eq_compl (z : A) :
    IsMVFrame.pseudocompl z = @Compl.compl A (IsMVFrame.frame A).toCompl z := by
  let _ : Order.Frame A := IsMVFrame.frame A
  refine le_antisymm ?_ ?_
  · exact le_compl_iff_disjoint_right.mpr
      (disjoint_iff.mpr (IsMVFrame.pseudocompl_inf_self z))
  · exact IsMVFrame.le_pseudocompl_iff.mpr compl_inf_eq_bot

/-- Every pseudocomplement `z*` belongs to the Boolean skeleton of `A`. -/
theorem IsMVFrame.isBoolean_pseudocompl (z : A) : IsBoolean (IsMVFrame.pseudocompl z) := by
  let p := IsMVFrame.pseudocompl z
  have hle : mvAdd p p ≤ p := by
    rw [IsMVFrame.le_pseudocompl_iff, IsMVFrame.inf_eq_mvInf, IsMVFrame.bot_eq_mvZero]
    have hinf_le : mvLe (mvInf (mvAdd p p) z) (mvAdd (mvInf p z) (mvInf p z)) := by
      rw [mvInf_mvAdd, mvAdd_mvInf, mvAdd_mvInf]
      refine le_mvInf (le_mvInf (mvInf_le_left _ _) ?_) (le_mvInf ?_ ?_)
      · exact mvLe_trans (mvInf_le_right _ _) (mvLe_mvAdd_right p z)
      · exact mvLe_trans (mvInf_le_right _ _) (mvLe_mvAdd_left z p)
      · exact mvLe_trans (mvInf_le_right _ _) (mvLe_mvAdd_left z z)
    have hpz : mvInf p z = mvZero := by
      rw [← IsMVFrame.inf_eq_mvInf, IsMVFrame.pseudocompl_inf_self, IsMVFrame.bot_eq_mvZero]
    rw [hpz, mvAdd_zero] at hinf_le
    exact mvLe_zero_iff.mp hinf_le
  exact mvLe_antisymm (IsMVFrame.le_iff.mp hle) (mvLe_mvAdd_left p p)

/-- Every element of a complete MV-algebra satisfies `z ≤ z**`. -/
theorem IsMVFrame.le_pseudocompl_pseudocompl (z : A) :
    z ≤ IsMVFrame.pseudocompl (IsMVFrame.pseudocompl z) :=
  IsMVFrame.le_pseudocompl_iff.mpr (by rw [inf_comm]; exact IsMVFrame.pseudocompl_inf_self z)

/-- Antitonicity of pseudocomplementation: `x ≤ y → y* ≤ x*`. -/
theorem IsMVFrame.pseudocompl_anti {x y : A} (h : x ≤ y) :
    IsMVFrame.pseudocompl y ≤ IsMVFrame.pseudocompl x :=
  IsMVFrame.le_pseudocompl_iff.mpr <| le_antisymm
    ((inf_le_inf_left (IsMVFrame.pseudocompl y) h).trans (IsMVFrame.pseudocompl_inf_self y).le)
    bot_le

/-- Double pseudocomplementation is monotone: `x ≤ y → x** ≤ y**`. -/
theorem IsMVFrame.pseudocompl_pseudocompl_mono {x y : A} (h : x ≤ y) :
    IsMVFrame.pseudocompl (IsMVFrame.pseudocompl x) ≤
      IsMVFrame.pseudocompl (IsMVFrame.pseudocompl y) :=
  IsMVFrame.pseudocompl_anti (IsMVFrame.pseudocompl_anti h)

/-- On Boolean elements, `pseudocompl e` coincides with `mvNeg e`. -/
theorem IsMVFrame.pseudocompl_of_isBoolean {e : A} (he : IsBoolean e) :
    IsMVFrame.pseudocompl e = mvNeg e := by
  refine le_antisymm ?_ (IsMVFrame.le_pseudocompl_iff.mpr ?_)
  · have hp : IsMVFrame.pseudocompl e ⊓ e = ⊥ := IsMVFrame.pseudocompl_inf_self e
    rw [IsMVFrame.inf_eq_mvInf, IsMVFrame.bot_eq_mvZero] at hp
    have hle : mvSub (IsMVFrame.pseudocompl e) (mvNeg e) = mvZero := by
      rw [mvSub_def, mvNeg_neg]
      exact mvLe_zero_iff.mp (hp ▸ mvMul_le_mvInf _ _)
    exact IsMVFrame.le_iff.mpr (mvLe_iff_mvSub_eq_zero.mpr hle)
  · rw [IsMVFrame.inf_eq_mvInf, mvInf_comm, he.mvInf_mvNeg, IsMVFrame.bot_eq_mvZero]

/-- Every Boolean element of a complete MV-algebra satisfies `e** = e`. -/
theorem IsMVFrame.pseudocompl_pseudocompl_of_isBoolean {e : A} (he : IsBoolean e) :
    IsMVFrame.pseudocompl (IsMVFrame.pseudocompl e) = e := by
  rw [IsMVFrame.pseudocompl_of_isBoolean he, IsMVFrame.pseudocompl_of_isBoolean he.mvNeg,
    mvNeg_neg]

/-- `BooleanSkeleton A` is closed under arbitrary suprema of `A`. -/
theorem IsMVFrame.booleanSkeleton_sSup_mem {S : Set A} (hS : ∀ x ∈ S, IsBoolean x) :
    IsBoolean (sSup S) := by
  have hiff : mvAdd (sSup S) (sSup S) = sSup S ↔ mvInf (sSup S) (mvNeg (sSup S)) = mvZero :=
    (isBoolean_tfae (sSup S)).out 1 4
  rw [isBoolean_iff, hiff, ← IsMVFrame.inf_eq_mvInf, ← IsMVFrame.bot_eq_mvZero, inf_comm,
    IsMVFrame.inf_sSup_eq]
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) bot_le
  have hle : mvNeg (sSup S) ⊓ s ≤ mvNeg s ⊓ s :=
    inf_le_inf_right s (IsMVFrame.mvNeg_le_mvNeg_iff.mpr (le_sSup hs))
  have h0 : mvNeg s ⊓ s = ⊥ := by
    rw [IsMVFrame.inf_eq_mvInf, mvInf_comm, (hS s hs).mvInf_mvNeg, IsMVFrame.bot_eq_mvZero]
  exact hle.trans h0.le

/-- `BooleanSkeleton A` is closed under arbitrary infima of `A`. -/
theorem IsMVFrame.booleanSkeleton_sInf_mem {S : Set A} (hS : ∀ x ∈ S, IsBoolean x) :
    IsBoolean (sInf S) := by
  rw [IsMVFrame.sInf_eq_mvNeg_sSup_mvNeg]
  refine IsBoolean.mvNeg (IsMVFrame.booleanSkeleton_sSup_mem ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact (hS x hx).mvNeg

/-- The bundled Boolean skeleton `booleanSkeletonSubalgebra A` of a complete MV-algebra is a
complete MV-subalgebra. -/
theorem IsMVFrame.isCompleteSubalgebra_booleanSkeletonSubalgebra :
    (booleanSkeletonSubalgebra A).IsCompleteSubalgebra :=
  fun _ hT ↦ IsMVFrame.booleanSkeleton_sSup_mem fun _ hx ↦ hT hx

/-- Canonical diamond-free `CompleteBooleanAlgebra` instance on the bundled Boolean skeleton
`booleanSkeletonSubalgebra A` of a complete MV-algebra, whose order, joins, and meets agree with
those of `A` and `IsCompleteSubalgebra.completeLattice`. -/
noncomputable instance instCompleteBooleanAlgebraBooleanSkeletonSubalgebra :
    CompleteBooleanAlgebra (booleanSkeletonSubalgebra A) :=
  { (IsMVFrame.isCompleteSubalgebra_booleanSkeletonSubalgebra (A := A)).completeLattice with
    le_sup_inf x y z := by
      change mvInf (mvSup x.val y.val) (mvSup x.val z.val) ≤ mvSup x.val (mvInf y.val z.val)
      rw [← mvSup_mvInf_left]
    compl x := mvNeg x
    sdiff x y := mvInf x (mvNeg y)
    himp x y := mvSup (mvNeg x) y
    inf_compl_le_bot x := by
      change mvInf x.val (mvNeg x.val) ≤ mvZero
      rw [IsBoolean.mvInf_mvNeg x.property]
    top_le_sup_compl x := by
      change mvOne ≤ mvSup x.val (mvNeg x.val)
      rw [IsBoolean.mvSup_mvNeg x.property]
    sdiff_eq _ _ := rfl
    himp_eq _ _ := Subtype.ext (mvSup_comm _ _) }

@[simp, norm_cast] theorem coe_sSup_booleanSkeletonSubalgebra
    (S : Set (booleanSkeletonSubalgebra A)) :
    ((sSup S : booleanSkeletonSubalgebra A) : A) = sSup (Subtype.val '' S) := rfl

@[simp, norm_cast] theorem coe_sInf_booleanSkeletonSubalgebra
    (S : Set (booleanSkeletonSubalgebra A)) :
    ((sInf S : booleanSkeletonSubalgebra A) : A) = sInf (Subtype.val '' S) := rfl

@[simp, norm_cast] theorem coe_iSup_booleanSkeletonSubalgebra {ι : Sort*}
    (f : ι → booleanSkeletonSubalgebra A) :
    ((⨆ i, f i : booleanSkeletonSubalgebra A) : A) = ⨆ i, (f i : A) := by
  rw [iSup, coe_sSup_booleanSkeletonSubalgebra, ← Set.range_comp]; rfl

@[simp, norm_cast] theorem coe_iInf_booleanSkeletonSubalgebra {ι : Sort*}
    (f : ι → booleanSkeletonSubalgebra A) :
    ((⨅ i, f i : booleanSkeletonSubalgebra A) : A) = ⨅ i, (f i : A) := by
  rw [iInf, coe_sInf_booleanSkeletonSubalgebra, ← Set.range_comp]; rfl

/-- `CompleteBooleanAlgebra` structure on the subtype `BooleanSkeleton A` extending
`BooleanSkeleton.instBooleanAlgebra` definitionally (`toBooleanAlgebra = instBooleanAlgebra`).
Exposed as an `instance_reducible` `def` rather than a global `instance` because `BooleanSkeleton`
is an `abbrev` for `{e : A // mvAdd e e = e}`, on which `[CompleteLattice A]` already synthesizes
`Subtype.partialOrder`; use `booleanSkeletonSubalgebra A` for global typeclass synthesis. -/
@[expose, instance_reducible]
noncomputable def BooleanSkeleton.completeBooleanAlgebra :
    CompleteBooleanAlgebra (BooleanSkeleton A) :=
  { BooleanSkeleton.instBooleanAlgebra (A := A) with
    sSup S := ⟨sSup (Subtype.val '' S),
      IsMVFrame.booleanSkeleton_sSup_mem fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property⟩
    sInf S := ⟨sInf (Subtype.val '' S),
      IsMVFrame.booleanSkeleton_sInf_mem fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property⟩
    isLUB_sSup _ :=
      ⟨fun x hx ↦ BooleanSkeleton.le_iff.mpr (IsMVFrame.le_iff.mp (le_sSup ⟨x, hx, rfl⟩)),
       fun _ hy ↦ BooleanSkeleton.le_iff.mpr <| IsMVFrame.le_iff.mp <|
         sSup_le fun _ ⟨_, hx, hxe⟩ ↦
           hxe ▸ IsMVFrame.le_iff.mpr (BooleanSkeleton.le_iff.mp (hy hx))⟩
    isGLB_sInf _ :=
      ⟨fun x hx ↦ BooleanSkeleton.le_iff.mpr (IsMVFrame.le_iff.mp (sInf_le ⟨x, hx, rfl⟩)),
       fun _ hy ↦ BooleanSkeleton.le_iff.mpr <| IsMVFrame.le_iff.mp <|
         le_sInf fun _ ⟨_, hx, hxe⟩ ↦
           hxe ▸ IsMVFrame.le_iff.mpr (BooleanSkeleton.le_iff.mp (hy hx))⟩ }

/-- Canonical order isomorphism between `booleanSkeletonSubalgebra A` and `BooleanSkeleton A`
(endowed with `BooleanSkeleton.instBooleanAlgebra`). -/
@[expose] def booleanSkeletonSubalgebraOrderIso :
    @OrderIso (booleanSkeletonSubalgebra A) (BooleanSkeleton A) _
      BooleanSkeleton.instBooleanAlgebra.toLE where
  toFun x := ⟨x.val, isBoolean_iff.mp x.property⟩
  invFun x := ⟨x.val, isBoolean_iff.mpr x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro _ _
    exact IsMVFrame.le_iff.symm

end PseudocomplAndBoolean

/-! ### Section 4: Principal Lower Intervals, Atomistic Decomposition, and Chain Dichotomy -/

section IntervalAndAtomistic
variable {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]

namespace Interval

omit [CompleteLattice A] [IsMVFrame A] in
/-- Coercion `Interval A a → A` is injective. -/
theorem coe_injective {a : A} : Function.Injective (Subtype.val : Interval A a → A) :=
  Subtype.val_injective

/-- Induced `CompleteLattice` structure on the principal lower interval `Interval A a`, with
joins agreeing with `A`. -/
instance instCompleteLattice {a : A} : CompleteLattice (Interval A a) where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  lt x y := x.val < y.val
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := mvSup x y
  le_sup_left x y :=
    IsMVFrame.le_iff.mpr (by rw [Interval.coe_mvSup]; exact mvLe_mvSup_left x.val y.val)
  le_sup_right x y :=
    IsMVFrame.le_iff.mpr (by rw [Interval.coe_mvSup]; exact mvLe_mvSup_right x.val y.val)
  sup_le _ _ _ h1 h2 := IsMVFrame.le_iff.mpr
    (by rw [Interval.coe_mvSup]; exact mvSup_le (IsMVFrame.le_iff.mp h1) (IsMVFrame.le_iff.mp h2))
  inf x y := mvInf x y
  inf_le_left x y :=
    IsMVFrame.le_iff.mpr (by rw [Interval.coe_mvInf]; exact mvInf_le_left x.val y.val)
  inf_le_right x y :=
    IsMVFrame.le_iff.mpr (by rw [Interval.coe_mvInf]; exact mvInf_le_right x.val y.val)
  le_inf _ _ _ h1 h2 := IsMVFrame.le_iff.mpr
    (by rw [Interval.coe_mvInf]; exact le_mvInf (IsMVFrame.le_iff.mp h1) (IsMVFrame.le_iff.mp h2))
  top := mvOne
  bot := mvZero
  le_top x := IsMVFrame.le_iff.mpr (by rw [Interval.coe_mvOne]; exact x.property)
  bot_le x := IsMVFrame.le_iff.mpr (by rw [Interval.coe_mvZero]; exact zero_mvLe x.val)
  sSup S := ⟨sSup (Subtype.val '' S),
    IsMVFrame.le_iff.mp (sSup_le fun _ ⟨x, _, hx⟩ ↦ hx ▸ IsMVFrame.le_iff.mpr x.property)⟩
  sInf S := ⟨a ⊓ sInf (Subtype.val '' S), IsMVFrame.le_iff.mp inf_le_left⟩
  isLUB_sSup _ := ⟨fun x hx ↦ le_sSup ⟨x, hx, rfl⟩,
    fun _ hy ↦ sSup_le fun _ ⟨_, hx, hx'⟩ ↦ hx' ▸ hy hx⟩
  isGLB_sInf _ := ⟨fun x hx ↦ inf_le_of_right_le (sInf_le ⟨x, hx, rfl⟩),
    fun y hy ↦ le_inf (IsMVFrame.le_iff.mpr y.property) (le_sInf fun _ ⟨_, hx, hx'⟩ ↦ hx' ▸ hy hx)⟩

/-- On `Interval A a`, the complete-lattice order agrees with `mvLe`. -/
instance instIsMVFrame {a : A} : IsMVFrame (Interval A a) where
  le_iff_mvLe x y :=
    (IsMVFrame.le_iff (A := A) (x := x.val) (y := y.val)).trans Interval.mvLe_iff.symm

@[simp, norm_cast] theorem coe_sSup {a : A} (S : Set (Interval A a)) :
    ((sSup S : Interval A a) : A) = sSup (Subtype.val '' S) := rfl

@[simp, norm_cast] theorem coe_iSup {a : A} {ι : Sort*} (f : ι → Interval A a) :
    ((⨆ i, f i : Interval A a) : A) = ⨆ i, (f i : A) := by
  rw [iSup, coe_sSup, ← Set.range_comp]; rfl

@[simp, norm_cast] theorem coe_sInf {a : A} (S : Set (Interval A a)) :
    ((sInf S : Interval A a) : A) = a ⊓ sInf (Subtype.val '' S) := rfl

@[simp, norm_cast] theorem coe_iInf {a : A} {ι : Sort*} (f : ι → Interval A a) :
    ((⨅ i, f i : Interval A a) : A) = a ⊓ ⨅ i, (f i : A) := by
  rw [iInf, coe_sInf, ← Set.range_comp]; rfl

/-- When `e : booleanSkeletonSubalgebra A` is an atom, the interval `Interval A e.1` is a complete
MV-chain. -/
theorem isMVChain_of_isAtom_booleanSkeleton {e : booleanSkeletonSubalgebra A} (he : IsAtom e) :
    IsMVChain (Interval A e.val) := by
  have hnt : Nontrivial (Interval A e.val) :=
    ⟨⟨mvZero, mvOne, fun h ↦ he.ne_bot (Subtype.ext (by
      have hv := congrArg Subtype.val h
      rw [Interval.coe_mvZero, Interval.coe_mvOne] at hv
      exact hv.symm))⟩⟩
  refine ⟨hnt, fun x y ↦ ?_⟩
  have hbool_or (u : Interval A e.val) (hu : IsBoolean u) : u = mvZero ∨ u = mvOne := by
    have huA : IsBoolean u.val := by
      rw [isBoolean_iff] at hu ⊢
      simpa [Interval.coe_mvAdd_of_isBoolean
          (isBoolean_iff.mp e.property)] using congrArg Subtype.val hu
    let uB : booleanSkeletonSubalgebra A := ⟨u.val, huA⟩
    have hue : uB ≤ e := IsMVFrame.le_iff (A := A).mpr u.property
    rcases he.le_iff.mp hue with h0 | h1
    · exact Or.inl (Subtype.ext (congrArg Subtype.val h0 : u.val = mvZero))
    · exact Or.inr (Subtype.ext ((congrArg Subtype.val h1).trans Interval.coe_mvOne.symm))
  let a := mvSub x y
  let b := mvSub y x
  let pa := IsMVFrame.pseudocompl a
  let pb := IsMVFrame.pseudocompl b
  have hab_disj : IsMVFrame.pseudocompl pa ⊓ IsMVFrame.pseudocompl pb = ⊥ := by
    have hle_pa : b ≤ pa := IsMVFrame.le_pseudocompl_iff.mpr (by
      rw [IsMVFrame.inf_eq_mvInf, mvInf_comm, IsMVFrame.bot_eq_mvZero]
      exact mvSub_mvInf_mvSub x y)
    have hppb : IsMVFrame.pseudocompl pa ≤ pb := IsMVFrame.pseudocompl_anti hle_pa
    refine le_antisymm ?_ bot_le
    calc IsMVFrame.pseudocompl pa ⊓ IsMVFrame.pseudocompl pb
        ≤ pb ⊓ IsMVFrame.pseudocompl pb := inf_le_inf_right _ hppb
      _ = ⊥ := by rw [inf_comm]; exact IsMVFrame.pseudocompl_inf_self pb
  rcases hbool_or (IsMVFrame.pseudocompl pa) (IsMVFrame.isBoolean_pseudocompl pa) with ha0 | ha1
  · left
    rw [mvLe_iff_mvSub_eq_zero, ← IsMVFrame.bot_eq_mvZero]
    refine le_antisymm ?_ bot_le
    calc a ≤ IsMVFrame.pseudocompl pa := IsMVFrame.le_pseudocompl_pseudocompl a
      _ = ⊥ := ha0.trans IsMVFrame.bot_eq_mvZero.symm
  · right
    have hb0 : IsMVFrame.pseudocompl pb = ⊥ := by
      have : (⊤ : Interval A e.val) ⊓ IsMVFrame.pseudocompl pb = ⊥ := by
        simpa [IsMVFrame.top_eq_mvOne, ha1] using hab_disj
      simpa using this
    rw [mvLe_iff_mvSub_eq_zero, ← IsMVFrame.bot_eq_mvZero]
    refine le_antisymm ?_ bot_le
    calc b ≤ IsMVFrame.pseudocompl pb := IsMVFrame.le_pseudocompl_pseudocompl b
      _ = ⊥ := hb0

end Interval

end IntervalAndAtomistic

end MVAlgebra

namespace MVEquiv

section AtomisticDecomposition
variable {A : Type*} [MVAlgebra A] [CompleteLattice A] [MVAlgebra.IsMVFrame A]

/-- **Atomistic Boolean-skeleton decomposition**: when the Boolean skeleton of a complete
MV-algebra `A` is atomistic, `A` is MV-isomorphic to the product of the principal intervals
`[0, k]` indexed by the atoms `k` of `booleanSkeletonSubalgebra A`. -/
@[expose] noncomputable def piIntervalOfIsAtomistic
    [IsAtomistic (MVAlgebra.booleanSkeletonSubalgebra A)] :
    MVEquiv A (∀ k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e},
      MVAlgebra.Interval A k.val.val) where
  toEquiv :=
    { toFun := fun x k ↦ MVHom.intervalProj k.val.property x
      invFun := fun f ↦ ⨆ k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e}, (f k).val
      left_inv := fun x ↦ by
        have htop :
            (⨆ k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e}, (k.val : A)) = ⊤ := by
          have hB :
              (⨆ k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e}, k.val) = ⊤ := by
            have hs : sSup {e : MVAlgebra.booleanSkeletonSubalgebra A | IsAtom e} = ⊤ :=
              sSup_atoms_eq_top
            rw [← hs]
            refine le_antisymm (iSup_le fun k ↦ le_sSup k.property) (sSup_le fun e he ↦ ?_)
            exact le_iSup (fun k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e} ↦ k.val)
              ⟨e, he⟩
          have hv := congrArg Subtype.val hB
          rw [MVAlgebra.coe_iSup_booleanSkeletonSubalgebra] at hv
          exact hv.trans MVAlgebra.IsMVFrame.top_eq_mvOne.symm
        calc (⨆ k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e},
              (MVHom.intervalProj k.val.property x).val)
            = ⨆ k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e}, x ⊓ (k.val : A) := by
              congr 1; ext k; exact (MVAlgebra.IsMVFrame.inf_eq_mvInf x (k.val : A)).symm
          _ = x ⊓ ⨆ k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e}, (k.val : A) := by
              symm; rw [iSup, MVAlgebra.IsMVFrame.inf_sSup_eq, iSup_range]
          _ = x ⊓ ⊤ := by rw [htop]
          _ = x := inf_top_eq x
      right_inv := fun f ↦ funext fun k₀ ↦ Subtype.ext <| by
        change MVAlgebra.mvInf (⨆ k, (f k).val) (k₀.val : A) = (f k₀).val
        rw [← MVAlgebra.IsMVFrame.inf_eq_mvInf, inf_comm, iSup,
          MVAlgebra.IsMVFrame.inf_sSup_eq, iSup_range]
        refine le_antisymm (iSup_le fun k ↦ ?_) ?_
        · by_cases hk : k = k₀
          · subst hk
            exact inf_le_right
          · have hne : k.val ≠ k₀.val := fun h ↦ hk (Subtype.ext h)
            have hdisj : Disjoint k.val k₀.val := k.property.disjoint_of_ne k₀.property hne
            have h0 : (k.val : A) ⊓ (k₀.val : A) = ⊥ := by
              have hv := congrArg Subtype.val hdisj.eq_bot
              change MVAlgebra.mvInf (k.val : A) (k₀.val : A) = MVAlgebra.mvZero at hv
              rw [MVAlgebra.IsMVFrame.inf_eq_mvInf, hv, MVAlgebra.IsMVFrame.bot_eq_mvZero]
            have hle : (k₀.val : A) ⊓ (f k).val ≤ (k.val : A) ⊓ (k₀.val : A) := by
              rw [inf_comm]
              exact inf_le_inf_right (k₀.val : A) (MVAlgebra.IsMVFrame.le_iff.mpr (f k).property)
            exact (hle.trans h0.le).trans bot_le
        · refine le_trans ?_ (le_iSup (fun k ↦ (k₀.val : A) ⊓ (f k).val) k₀)
          exact le_inf (MVAlgebra.IsMVFrame.le_iff.mpr (f k₀).property) le_rfl }
  map_mvZero' := funext fun k ↦ (MVHom.intervalProj k.val.property).map_mvZero
  map_mvNeg' x := funext fun k ↦ (MVHom.intervalProj k.val.property).map_mvNeg x
  map_mvAdd' x y := funext fun k ↦ (MVHom.intervalProj k.val.property).map_mvAdd x y

@[simp, grind =] theorem piIntervalOfIsAtomistic_apply
    [IsAtomistic (MVAlgebra.booleanSkeletonSubalgebra A)]
    (x : A) (k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e}) :
    (piIntervalOfIsAtomistic (A := A) x k : A) = x ⊓ (k.val : A) :=
  (MVAlgebra.IsMVFrame.inf_eq_mvInf x (k.val : A)).symm

@[simp, grind =] theorem piIntervalOfIsAtomistic_symm_apply
    [IsAtomistic (MVAlgebra.booleanSkeletonSubalgebra A)]
    (f : ∀ k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e},
      MVAlgebra.Interval A k.val.val) :
    (piIntervalOfIsAtomistic (A := A)).symm f =
      ⨆ k : {e : MVAlgebra.booleanSkeletonSubalgebra A // IsAtom e}, (f k).val := rfl

end AtomisticDecomposition

end MVEquiv

namespace MVAlgebra

section ChainClassification

private lemma coe_mvNSMul_unitInterval (n : ℕ) (x : unitInterval) :
    ((mvNSMul n x : unitInterval) : ℝ) = min (n * (x : ℝ)) 1 := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  induction n with
  | zero => simp [coe_mvZero_icc]
  | succ n ih =>
    rw [mvNSMul_succ, coe_mvAdd_icc, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases le_total ((n : ℝ) * (x : ℝ)) 1 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_right (le_add_of_nonneg_right x.property.1),
        min_eq_right (h.trans (le_add_of_nonneg_right x.property.1))]

/-- Every complete MV-chain is simple. -/
theorem IsMVFrame.isSimple_of_isMVChain {C : Type*} [MVAlgebra C] [CompleteLattice C]
    [IsMVFrame C] (hc : IsMVChain C) : IsSimple C :=
  (isSimple_iff_isArchimedean_and_isChain C).mpr ⟨IsMVFrame.isArchimedeanMV C, hc⟩

private lemma mvHom_unitInterval_reflects_le {C : Type*} [MVAlgebra C] [CompleteLattice C]
    [IsMVFrame C] (hc : IsMVChain C) (φ : MVHom C unitInterval)
    (hinj : Function.Injective φ) {x y : C} : φ x ≤ φ y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ mvLe_icc_iff.mp (φ.map_mvLe (IsMVFrame.le_iff.mp h))⟩
  rcases hc.2 x y with hxy | hyx
  · exact IsMVFrame.le_iff.mpr hxy
  · have h' := mvLe_icc_iff.mp (φ.map_mvLe hyx)
    exact (hinj (le_antisymm h' h)).ge

private lemma coe_mvSub_unitInterval {x y : unitInterval} (h : y ≤ x) :
    ((mvSub x y : unitInterval) : ℝ) = (x : ℝ) - (y : ℝ) := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  rw [mvSub_def, coe_mvMul_icc, coe_mvNeg_icc]
  have hle : (y : ℝ) ≤ (x : ℝ) := h
  have h0 : 0 ≤ (x : ℝ) - (y : ℝ) := sub_nonneg.mpr hle
  rw [show (x : ℝ) + (1 - (y : ℝ)) - 1 = (x : ℝ) - (y : ℝ) by ring, max_eq_left h0]

private theorem exists_mvEquiv_icc_of_least_pos {C : Type*} [MVAlgebra C] [CompleteLattice C]
    [IsMVFrame C] (hc : IsMVChain C) (e : C) (he_pos : ⊥ < e)
    (he_min : ∀ x : C, ⊥ < x → e ≤ x) :
    ∃ N : ℕ, let _ : Fact ((0 : ℤ) ≤ (N : ℤ) + 1) := ⟨by omega⟩
      Nonempty (MVEquiv C (Set.Icc (0 : ℤ) ((N : ℤ) + 1))) := by
  have hsimp := IsMVFrame.isSimple_of_isMVChain hc
  let φ := hsimp.unitIntervalHom
  have hinj : Function.Injective φ := hsimp.unitIntervalHom_injective
  have hreflect : ∀ {x y : C}, φ x ≤ φ y ↔ x ≤ y := mvHom_unitInterval_reflects_le hc φ hinj
  have hφe_pos : (0 : ℝ) < (φ e : ℝ) := by
    have hle : 0 ≤ (φ e : ℝ) := (φ e).property.1
    refine lt_of_le_of_ne hle fun h0 ↦ he_pos.ne' (hinj ?_)
    rw [IsMVFrame.bot_eq_mvZero, φ.map_mvZero]
    exact Subtype.ext h0.symm
  have hex : ∃ m : ℕ, 1 ≤ (m : ℝ) * (φ e : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (φ e : ℝ))
    refine ⟨m, ?_⟩
    have := mul_le_mul_of_nonneg_right hm.le hφe_pos.le
    rwa [div_mul_cancel₀ _ hφe_pos.ne'] at this
  classical
  let M := Nat.find hex
  have hM_spec : 1 ≤ (M : ℝ) * (φ e : ℝ) := Nat.find_spec hex
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero, zero_mul] at hM_spec; linarith
  let N := M - 1
  have hMN : M = N + 1 := (Nat.sub_add_cancel hM_pos).symm
  have hN_lt : (N : ℝ) * (φ e : ℝ) < 1 := by
    have hmin := Nat.find_min hex (Nat.sub_lt hM_pos zero_lt_one)
    push Not at hmin
    exact hmin
  have hM_eq : (M : ℝ) * (φ e : ℝ) = 1 := by
    let r := mvSub mvOne (mvNSMul N e)
    have hφNe : ((φ (mvNSMul N e) : unitInterval) : ℝ) = (N : ℝ) * (φ e : ℝ) := by
      rw [φ.map_mvNSMul, coe_mvNSMul_unitInterval, min_eq_left hN_lt.le]
    have hφr : ((φ r : unitInterval) : ℝ) = 1 - (N : ℝ) * (φ e : ℝ) := by
      dsimp only [r]
      have hle1 : φ (mvNSMul N e) ≤ mvOne := mvLe_icc_iff.mp (mvLe_one _)
      rw [φ.map_mvSub, φ.map_mvOne, coe_mvSub_unitInterval hle1]
      let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
      rw [coe_mvOne_icc, hφNe]
    have hr_pos : ⊥ < r := by
      refine lt_of_le_of_ne bot_le fun h0 ↦ ?_
      have hr0 : r = mvZero := h0.symm.trans IsMVFrame.bot_eq_mvZero
      have hv : ((φ r : unitInterval) : ℝ) = 0 := by rw [hr0, φ.map_mvZero]; rfl
      linarith [hφr, hN_lt]
    have hr_le : r ≤ e := by
      rw [← hreflect]
      change (φ r : ℝ) ≤ (φ e : ℝ)
      rw [hMN, Nat.cast_add, Nat.cast_one] at hM_spec
      rw [hφr]
      linarith
    have her : r = e := le_antisymm hr_le (he_min r hr_pos)
    have hφeq := congrArg (fun u : unitInterval ↦ (u : ℝ)) (congrArg φ her)
    rw [hφr] at hφeq
    rw [hMN, Nat.cast_add, Nat.cast_one]
    linarith
  have hφe_val : (φ e : ℝ) = 1 / ((N : ℝ) + 1) := by
    rw [hMN, Nat.cast_add, Nat.cast_one] at hM_eq
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    exact eq_div_of_mul_eq hpos.ne' (by linarith)
  have hφ_nsmul : ∀ k ≤ N + 1,
      ((φ (mvNSMul k e) : unitInterval) : ℝ) = (k : ℝ) / ((N : ℝ) + 1) := by
    intro k hk
    rw [φ.map_mvNSMul, coe_mvNSMul_unitInterval, hφe_val, mul_one_div]
    have hle1 : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hk
    exact min_eq_left hle1
  let ψFun : Set.Icc (0 : ℤ) ((N : ℤ) + 1) → C := fun k ↦ mvNSMul k.val.toNat e
  have hψ_val : ∀ k : Set.Icc (0 : ℤ) ((N : ℤ) + 1),
      ((φ (ψFun k) : unitInterval) : ℝ) = (k.val : ℝ) / ((N : ℝ) + 1) := fun k ↦ by
    have hk_le : k.val.toNat ≤ N + 1 := by have := k.property.1; have := k.property.2; omega
    have hk_eq : (k.val.toNat : ℝ) = (k.val : ℝ) := by
      have : (k.val.toNat : ℤ) = k.val := Int.toNat_of_nonneg k.property.1
      exact_mod_cast this
    rw [← hk_eq]
    exact hφ_nsmul k.val.toNat hk_le
  have hψ_inj : Function.Injective ψFun := fun k₁ k₂ h ↦ by
    have hv := congrArg (fun c : C ↦ (φ c : ℝ)) h
    rw [hψ_val k₁, hψ_val k₂] at hv
    have hpos : ((N : ℝ) + 1) ≠ 0 := by positivity
    have heqR : (k₁.val : ℝ) = (k₂.val : ℝ) := (div_left_inj₀ hpos).mp hv
    exact Subtype.ext (by exact_mod_cast heqR)
  have hψ_surj : Function.Surjective ψFun := fun x ↦ by
    have hx0 : 0 ≤ ((N : ℝ) + 1) * (φ x : ℝ) := mul_nonneg (by positivity) (φ x).property.1
    let k := Nat.floor (((N : ℝ) + 1) * (φ x : ℝ))
    have hk_le_real : (k : ℝ) ≤ ((N : ℝ) + 1) * (φ x : ℝ) := Nat.floor_le hx0
    have hk_lt_real : ((N : ℝ) + 1) * (φ x : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_bound : k ≤ N + 1 := by
      have h1 : (k : ℝ) ≤ (N : ℝ) + 1 :=
        hk_le_real.trans (mul_le_of_le_one_right (by positivity) (φ x).property.2)
      exact_mod_cast h1
    let kI : Set.Icc (0 : ℤ) ((N : ℤ) + 1) := ⟨(k : ℤ), by omega, by omega⟩
    have hle_kx : ψFun kI ≤ x := by
      rw [← hreflect]
      change (φ (ψFun kI) : ℝ) ≤ (φ x : ℝ)
      rw [hψ_val kI]
      have h1 : ((k : ℤ) : ℝ) ≤ ((N : ℝ) + 1) * (φ x : ℝ) := by exact_mod_cast hk_le_real
      exact (div_le_iff₀' (by positivity)).mpr h1
    let d := mvSub x (ψFun kI)
    have hφd_lt : (φ d : ℝ) < (φ e : ℝ) := by
      dsimp only [d]
      rw [φ.map_mvSub, coe_mvSub_unitInterval (hreflect.mpr hle_kx), hψ_val kI, hφe_val]
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hkI_cast : ((kI.val : ℤ) : ℝ) = (k : ℝ) := by simp [kI]
      rw [hkI_cast, one_div]
      have hlt' : (((N : ℝ) + 1) * (φ x : ℝ) - (k : ℝ)) / ((N : ℝ) + 1) <
          1 / ((N : ℝ) + 1) :=
        div_lt_div_of_pos_right (by linarith) hpos
      rw [sub_div, mul_div_cancel_left₀ _ hpos.ne', one_div] at hlt'
      exact hlt'
    have hd_lt : d < e := lt_of_le_of_ne (hreflect.mp hφd_lt.le) fun hde ↦ by
      rw [hde] at hφd_lt; exact lt_irrefl _ hφd_lt
    have hd_bot : d = ⊥ := by
      by_contra hne
      have hlt : ⊥ < d := lt_of_le_of_ne bot_le (Ne.symm hne)
      exact absurd (he_min d hlt) hd_lt.not_ge
    have hxk : x = ψFun kI := by
      rw [IsMVFrame.bot_eq_mvZero, ← mvLe_iff_mvSub_eq_zero, ← IsMVFrame.le_iff] at hd_bot
      exact le_antisymm hd_bot hle_kx
    exact ⟨kI, hxk.symm⟩
  let _ : Fact ((0 : ℤ) ≤ (N : ℤ) + 1) := ⟨by omega⟩
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let ψHom : MVHom (Set.Icc (0 : ℤ) ((N : ℤ) + 1)) C :=
    { toFun := ψFun
      map_mvZero' := mvNSMul_zero e
      map_mvNeg' := fun k ↦ hinj <| by
        apply Subtype.ext
        have h1 : ((φ (ψFun (mvNeg k)) : unitInterval) : ℝ) =
            ((N : ℤ) + 1 - k.val : ℤ) / ((N : ℝ) + 1) := hψ_val (mvNeg k)
        have h2 : ((φ (mvNeg (ψFun k)) : unitInterval) : ℝ) = 1 - (k.val : ℝ) / ((N : ℝ) + 1) := by
          rw [φ.map_mvNeg, coe_mvNeg_icc, hψ_val k]
        have hpos : ((N : ℝ) + 1) ≠ 0 := by positivity
        rw [h1, h2]
        push_cast
        field_simp [hpos]
      map_mvAdd' := fun k₁ k₂ ↦ hinj <| by
        apply Subtype.ext
        have h1 : ((φ (ψFun (mvAdd k₁ k₂)) : unitInterval) : ℝ) =
            ((min (k₁.val + k₂.val) ((N : ℤ) + 1) : ℤ) : ℝ) / ((N : ℝ) + 1) := hψ_val (mvAdd k₁ k₂)
        have h2 : ((φ (mvAdd (ψFun k₁) (ψFun k₂)) : unitInterval) : ℝ) =
            min ((k₁.val : ℝ) / ((N : ℝ) + 1) + (k₂.val : ℝ) / ((N : ℝ) + 1)) 1 := by
          rw [φ.map_mvAdd, coe_mvAdd_icc, hψ_val k₁, hψ_val k₂]
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [h1, h2]
        push_cast
        rw [← add_div, ← min_div_div_right hpos.le, div_self hpos.ne'] }
  exact ⟨N, ⟨(MVEquiv.ofBijective ψHom ⟨hψ_inj, hψ_surj⟩).symm⟩⟩

private theorem dense_range_of_no_least_pos {C : Type*} [MVAlgebra C] [CompleteLattice C]
    [IsMVFrame C] (hc : IsMVChain C) (hno : ¬ ∃ e : C, ⊥ < e ∧ ∀ x : C, ⊥ < x → e ≤ x) :
    let hsimp := IsMVFrame.isSimple_of_isMVChain hc
    let φ := hsimp.unitIntervalHom
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → b ≤ 1 → a < b → ∃ x : C, a < (φ x : ℝ) ∧ (φ x : ℝ) < b := by
  intro hsimp φ a b ha0 hb1 hab
  have hinj : Function.Injective φ := hsimp.unitIntervalHom_injective
  have hreflect : ∀ {x y : C}, φ x ≤ φ y ↔ x ≤ y := mvHom_unitInterval_reflects_le hc φ hinj
  let S : Set ℝ := {r : ℝ | ∃ x : C, ⊥ < x ∧ r = (φ x : ℝ)}
  have hSne : S.Nonempty := by
    let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
    refine ⟨1, ⊤, ?_, by rw [IsMVFrame.top_eq_mvOne, φ.map_mvOne, coe_mvOne_icc]⟩
    rw [bot_lt_iff_ne_bot]
    exact fun h10 ↦ (nontrivial_iff_mvOne_ne_mvZero.mp hc.1)
      (by rw [← IsMVFrame.top_eq_mvOne, ← IsMVFrame.bot_eq_mvZero, h10])
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact (φ x).property.1⟩
  let d := sInf S
  have hd0 : d = 0 := by
    refine le_antisymm ?_ (le_csInf hSne fun _ ⟨x, _, hx⟩ ↦ hx ▸ (φ x).property.1)
    by_contra hpos
    push Not at hpos
    have hlt : d < 3 * d / 2 := by linarith
    obtain ⟨r₁, ⟨x₁, hx₁_pos, rfl⟩, hr₁_lt⟩ := (csInf_lt_iff hSbdd hSne).mp hlt
    have hd_le₁ : d ≤ (φ x₁ : ℝ) := csInf_le hSbdd ⟨x₁, hx₁_pos, rfl⟩
    rcases eq_or_lt_of_le hd_le₁ with h_eq | h_lt
    · push Not at hno
      obtain ⟨x₂, hx₂_pos, hx₂_lt⟩ : ∃ y : C, ⊥ < y ∧ ¬ x₁ ≤ y := hno x₁ hx₁_pos
      have hx₂_le : x₂ ≤ x₁ := by
        rcases hc.2 x₁ x₂ with hxy | hyx
        · exact absurd (IsMVFrame.le_iff.mpr hxy) hx₂_lt
        · exact IsMVFrame.le_iff.mpr hyx
      have hx₂_lt' : x₂ < x₁ := lt_of_le_of_ne hx₂_le fun h ↦ hx₂_lt h.ge
      have hφ₂_lt : (φ x₂ : ℝ) < (φ x₁ : ℝ) :=
        lt_of_le_of_ne (hreflect.mpr hx₂_lt'.le) fun h ↦ hx₂_lt'.ne (hinj (Subtype.ext h))
      have hdl : d ≤ (φ x₂ : ℝ) := csInf_le hSbdd ⟨x₂, hx₂_pos, rfl⟩
      linarith
    · obtain ⟨r₂, ⟨x₂, hx₂_pos, rfl⟩, hr₂_lt⟩ := (csInf_lt_iff hSbdd hSne).mp h_lt
      have hx₂_lt' : x₂ < x₁ := by
        refine lt_of_le_of_ne (hreflect.mp hr₂_lt.le) fun h ↦ ?_
        rw [h] at hr₂_lt; exact lt_irrefl _ hr₂_lt
      let z := mvSub x₁ x₂
      have hz_pos : ⊥ < z := by
        rw [bot_lt_iff_ne_bot, ne_eq, IsMVFrame.bot_eq_mvZero, ← mvLe_iff_mvSub_eq_zero,
          ← IsMVFrame.le_iff]
        exact hx₂_lt'.not_ge
      have hφz : (φ z : ℝ) = (φ x₁ : ℝ) - (φ x₂ : ℝ) := by
        dsimp only [z]
        rw [φ.map_mvSub, coe_mvSub_unitInterval (hreflect.mpr hx₂_lt'.le)]
      have hdl₂ : d ≤ (φ x₂ : ℝ) := csInf_le hSbdd ⟨x₂, hx₂_pos, rfl⟩
      have hdlz : d ≤ (φ z : ℝ) := csInf_le hSbdd ⟨z, hz_pos, rfl⟩
      linarith
  obtain ⟨r, ⟨x, hx_pos, rfl⟩, hx_lt⟩ :=
    (csInf_lt_iff hSbdd hSne).mp (hd0.symm ▸ sub_pos.mpr hab : d < b - a)
  have hφx_pos : 0 < (φ x : ℝ) := lt_of_le_of_ne (φ x).property.1 fun h0 ↦ hx_pos.ne' (hinj (by
    rw [IsMVFrame.bot_eq_mvZero, φ.map_mvZero]; exact Subtype.ext h0.symm))
  obtain ⟨k, hk⟩ := exists_nat_gt (a / (φ x : ℝ))
  have hka : a < (k : ℝ) * (φ x : ℝ) := (div_lt_iff₀ hφx_pos).mp hk
  classical
  let P : ℕ → Prop := fun n ↦ a < (n : ℝ) * (φ x : ℝ)
  have hP : ∃ n : ℕ, P n := ⟨k, hka⟩
  let k₀ := Nat.find hP
  have hk₀_gt : a < (k₀ : ℝ) * (φ x : ℝ) := Nat.find_spec hP
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero, zero_mul] at hk₀_gt; linarith
  have hk₀_prev : ((k₀ - 1 : ℕ) : ℝ) * (φ x : ℝ) ≤ a := by
    have hmin : ¬ P (k₀ - 1) := Nat.find_min hP (Nat.sub_lt hk₀_pos zero_lt_one)
    exact not_lt.mp hmin
  have hk₀_lt : (k₀ : ℝ) * (φ x : ℝ) < b := by
    have hcast : (k₀ : ℝ) = ((k₀ - 1 : ℕ) : ℝ) + 1 := by
      have := Nat.sub_add_cancel hk₀_pos; exact_mod_cast this.symm
    rw [hcast, add_mul, one_mul]
    linarith
  refine ⟨mvNSMul k₀ x, ?_, ?_⟩
  · rw [φ.map_mvNSMul, coe_mvNSMul_unitInterval, min_eq_left (hk₀_lt.le.trans hb1)]
    exact hk₀_gt
  · rw [φ.map_mvNSMul, coe_mvNSMul_unitInterval, min_eq_left (hk₀_lt.le.trans hb1)]
    exact hk₀_lt

/-- **Complete MV-chain dichotomy**: every complete MV-chain `C` is MV-isomorphic either to a
finite Łukasiewicz chain `Set.Icc (0 : ℤ) (N + 1)` (`N : ℕ`) or to the standard MV-algebra
`unitInterval`. -/
theorem IsMVFrame.exists_mvEquiv_icc_or_unitInterval_of_isMVChain {C : Type*} [MVAlgebra C]
    [CompleteLattice C] [IsMVFrame C] (hc : IsMVChain C) :
    (∃ N : ℕ, let _ : Fact ((0 : ℤ) ≤ (N : ℤ) + 1) := ⟨by omega⟩
      Nonempty (MVEquiv C (Set.Icc (0 : ℤ) ((N : ℤ) + 1)))) ∨
      Nonempty (MVEquiv C unitInterval) := by
  by_cases hleast : ∃ e : C, ⊥ < e ∧ ∀ x : C, ⊥ < x → e ≤ x
  · obtain ⟨e, he_pos, he_min⟩ := hleast
    exact Or.inl (exists_mvEquiv_icc_of_least_pos hc e he_pos he_min)
  · right
    have hsimp := IsMVFrame.isSimple_of_isMVChain hc
    let φ := hsimp.unitIntervalHom
    have hinj : Function.Injective φ := hsimp.unitIntervalHom_injective
    have hreflect : ∀ {x y : C}, φ x ≤ φ y ↔ x ≤ y := mvHom_unitInterval_reflects_le hc φ hinj
    have hdense := dense_range_of_no_least_pos hc hleast
    let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
    have hsurj : Function.Surjective φ := fun r ↦ by
      by_cases hr0 : r = 0
      · exact ⟨⊥, by rw [hr0, IsMVFrame.bot_eq_mvZero, φ.map_mvZero]; rfl⟩
      by_cases hr1 : r = 1
      · refine ⟨⊤, Subtype.ext ?_⟩
        rw [hr1, IsMVFrame.top_eq_mvOne, φ.map_mvOne, coe_mvOne_icc]; rfl
      let S : Set C := {x : C | φ x ≤ r}
      let a := sSup S
      have hφa_eq : φ a = r := by
        refine le_antisymm ?_ ?_
        · by_contra hgt
          push Not at hgt
          obtain ⟨z, hz1, hz2⟩ := hdense r.property.1 (φ a).property.2 hgt
          have hz_ub : ∀ x ∈ S, x ≤ z := fun x hx ↦
            hreflect.mp (hx.trans (le_of_lt hz1))
          have haz : a ≤ z := sSup_le hz_ub
          exact absurd (hreflect.mpr haz) (not_le_of_gt hz2)
        · by_contra hlt
          push Not at hlt
          obtain ⟨z, hz1, hz2⟩ := hdense (φ a).property.1 r.property.2 hlt
          have hzS : z ∈ S := hz2.le
          have hza : z ≤ a := le_sSup hzS
          exact absurd (hreflect.mpr hza) (not_le_of_gt hz1)
      exact ⟨a, hφa_eq⟩
    exact ⟨MVEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

/-- **Complete atomistic product theorem**: every complete MV-algebra `A : Type u` with atomistic
Boolean skeleton is MV-isomorphic to a product of finite Łukasiewicz chains and copies of
`[0, 1]`. -/
theorem IsMVFrame.exists_mvEquiv_pi_icc_or_unitInterval_of_isAtomistic {A : Type u} [MVAlgebra A]
    [CompleteLattice A] [IsMVFrame A] [IsAtomistic (booleanSkeletonSubalgebra A)] :
    ∃ (I J : Type u) (n : I → ℕ),
      let _ (i : I) : Fact ((0 : ℤ) ≤ (n i : ℤ) + 1) := ⟨by omega⟩
      Nonempty (MVEquiv A ((∀ i : I, Set.Icc (0 : ℤ) ((n i : ℤ) + 1)) × (J → unitInterval))) := by
  let K := {e : booleanSkeletonSubalgebra A // IsAtom e}
  have hchain : ∀ k : K, IsMVChain (Interval A k.val.val) := fun k ↦
    Interval.isMVChain_of_isAtom_booleanSkeleton k.property
  have hclass : ∀ k : K,
      (∃ N : ℕ, let _ : Fact ((0 : ℤ) ≤ (N : ℤ) + 1) := ⟨by omega⟩
        Nonempty (MVEquiv (Interval A k.val.val) (Set.Icc (0 : ℤ) ((N : ℤ) + 1)))) ∨
        Nonempty (MVEquiv (Interval A k.val.val) unitInterval) := fun k ↦
    IsMVFrame.exists_mvEquiv_icc_or_unitInterval_of_isMVChain (hchain k)
  classical
  let P : K → Prop := fun k ↦
    ∃ N : ℕ, let _ : Fact ((0 : ℤ) ≤ (N : ℤ) + 1) := ⟨by omega⟩
      Nonempty (MVEquiv (Interval A k.val.val) (Set.Icc (0 : ℤ) ((N : ℤ) + 1)))
  let I := {k : K // P k}
  let J := {k : K // ¬ P k}
  let n : I → ℕ := fun i ↦ i.property.choose
  let _ (i : I) : Fact ((0 : ℤ) ≤ (n i : ℤ) + 1) := ⟨by omega⟩
  have eI : ∀ i : I, MVEquiv (Interval A i.val.val.val) (Set.Icc (0 : ℤ) ((n i : ℤ) + 1)) :=
    fun i ↦ i.property.choose_spec.some
  have eJ : ∀ j : J, MVEquiv (Interval A j.val.val.val) unitInterval := fun j ↦
    ((hclass j.val).resolve_left j.property).some
  let splitEquiv : (∀ k : K, Interval A k.val.val) ≃
      ((∀ i : I, Interval A i.val.val.val) × (∀ j : J, Interval A j.val.val.val)) :=
    { toFun := fun f ↦ (fun i ↦ f i.val, fun j ↦ f j.val)
      invFun := fun p k ↦ if hk : P k then p.1 ⟨k, hk⟩ else p.2 ⟨k, hk⟩
      left_inv := fun f ↦ funext fun k ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun p ↦ Prod.ext
        (funext fun ⟨k, hk⟩ ↦ by simp [hk])
        (funext fun ⟨k, hk⟩ ↦ by simp [hk]) }
  let splitMVEquiv : MVEquiv (∀ k : K, Interval A k.val.val)
      ((∀ i : I, Interval A i.val.val.val) × (∀ j : J, Interval A j.val.val.val)) :=
    { toEquiv := splitEquiv
      map_mvZero' := Prod.ext rfl rfl
      map_mvNeg' := fun _ ↦ Prod.ext rfl rfl
      map_mvAdd' := fun _ _ ↦ Prod.ext rfl rfl }
  let prodCongr : MVEquiv ((∀ i : I, Interval A i.val.val.val) ×
      (∀ j : J, Interval A j.val.val.val))
      ((∀ i : I, Set.Icc (0 : ℤ) ((n i : ℤ) + 1)) × (J → unitInterval)) :=
    { toEquiv := Equiv.prodCongr (MVEquiv.piCongrRight eI).toEquiv
        (MVEquiv.piCongrRight eJ).toEquiv
      map_mvZero' := Prod.ext (MVEquiv.piCongrRight eI).map_mvZero
        (MVEquiv.piCongrRight eJ).map_mvZero
      map_mvNeg' := fun p ↦ Prod.ext ((MVEquiv.piCongrRight eI).map_mvNeg p.1)
        ((MVEquiv.piCongrRight eJ).map_mvNeg p.2)
      map_mvAdd' := fun p q ↦ Prod.ext ((MVEquiv.piCongrRight eI).map_mvAdd p.1 q.1)
        ((MVEquiv.piCongrRight eJ).map_mvAdd p.2 q.2) }
  exact ⟨I, J, n, ⟨(MVEquiv.piIntervalOfIsAtomistic.trans splitMVEquiv).trans prodCongr⟩⟩

end ChainClassification

/-! ### Section 5: Concrete Completeness and Non-Completeness Witnesses -/

section Witnesses

/-- Positive witness: `unitInterval` (`[0, 1]`) is a complete MV-algebra (`IsMVFrame`). -/
theorem isMVFrame_unitInterval : IsMVFrame unitInterval :=
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  IsMVFrame.icc (1 : ℝ)

/-- Positive witness: the 3-element Łukasiewicz chain `Set.Icc (0 : ℤ) 2` is a complete
MV-algebra (`IsMVFrame`). -/
theorem isMVFrame_icc_two_int : IsMVFrame (Set.Icc (0 : ℤ) 2) :=
  IsMVFrame.icc (2 : ℤ)

/-- Negative witness: `MVAlgebra.ChangChain` admits no `CompleteLattice` making it an
`IsMVFrame`, since every complete MV-algebra is Archimedean whereas `ChangChain` is not. -/
theorem not_exists_isMVFrame_changChain :
    ¬ ∃ inst : CompleteLattice MVAlgebra.ChangChain,
        @IsMVFrame MVAlgebra.ChangChain _ inst := by
  rintro ⟨inst, h⟩
  exact ChangChain.not_isArchimedeanMV (@IsMVFrame.isArchimedeanMV MVAlgebra.ChangChain _ inst h)

end Witnesses

end MVAlgebra
