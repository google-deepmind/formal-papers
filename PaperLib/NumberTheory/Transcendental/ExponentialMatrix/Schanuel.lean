module

public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs

import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Consequences of Schanuel's Predimension Inequality and Conditional Independence of $e$ and $\pi$

This module establishes the tuple transcendence-degree characterizations of `AddChar.IsSchanuelExp`
and `Complex.SchanuelConjecture`, permanence of transcendence degree on subspaces of
`AddChar.algebraicLogs`, the implications from Schanuel's inequality to strong Baker,
Lindemann–Weierstrass, the four exponentials property $(2 \times 2)$, and all rectangular
$(r \times c)$-exponentials properties with $r, c \ge 2$, unconditional `[Nontrivial]` positive
separation witnesses via `AddChar.freeSchanuelExp` on `AddChar.FreeExpField`, and the conditional
algebraic independence of $e$ and $\pi$ (together with transcendence of $e + \pi$ and $e\pi$) under
`Complex.SchanuelConjecture`.

## Main declarations

- `AddChar.isSchanuelExp_iff_trdeg`, `Complex.schanuelConjecture_iff_trdeg`: tuple
  transcendence-degree characterizations of `AddChar.IsSchanuelExp` and
  `Complex.SchanuelConjecture`.
- `AddChar.IsSchanuelExp.fgDimNat_le_trdeg_adjoin_of_subset_algebraicLogs`,
  `AddChar.IsSchanuelExp.algebraicIndependent_rat_of_mem_algebraicLogs`,
  `AddChar.IsSchanuelExp.algebraicIndependent_integralClosure_of_mem_algebraicLogs`,
  `AddChar.IsSchanuelExp.isInhomogeneousBaker`, `AddChar.IsSchanuelExp.isHomogeneousBaker`,
  `AddChar.IsSchanuelExp.algebraicIndependent_apply_of_isAlgebraic`,
  `AddChar.IsSchanuelExp.algebraicIndependent_integralClosure_apply_of_isAlgebraic`,
  `AddChar.IsSchanuelExp.hasFourExponentials`, `AddChar.IsSchanuelExp.hasSixExponentials`,
  `AddChar.IsSchanuelExp.hasMatrixExponentials_of_two_le`: consequences of Schanuel's inequality.
- `AddChar.isInhomogeneousBaker_freeSchanuelExp`, `AddChar.isHomogeneousBaker_freeSchanuelExp`,
  `AddChar.hasFourExponentials_freeSchanuelExp`, `AddChar.hasSixExponentials_freeSchanuelExp`,
  `AddChar.hasMatrixExponentials_freeSchanuelExp_of_two_le`: unconditional positive separation
  witnesses via `AddChar.freeSchanuelExp`.
- `Complex.SchanuelConjecture.algebraicIndependent_rat_exp_one_pi`,
  `Complex.SchanuelConjecture.algebraicIndependent_integralClosure_exp_one_pi`,
  `Complex.SchanuelConjecture.algebraicIndependent_real_exp_one_pi`,
  `Complex.SchanuelConjecture.transcendental_rat_exp_one_add_pi`,
  `Complex.SchanuelConjecture.transcendental_rat_exp_one_mul_pi`: conditional algebraic
  independence of $e$ and $\pi$ and transcendence of $e + \pi$ and $e\pi$.

## References

* Thomas F. Bloom, Ernie Croot, *Integers with small digits in multiple bases*, arXiv:2509.02835
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal

section PrivateHelpers

private lemma trdeg_le_of_le_algebraicClosure {F : Type*} [Field F] [CharZero F]
    {K L : IntermediateField ℚ F}
    (h : K ≤ (algebraicClosure L F).restrictScalars ℚ) :
    Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ L := by
  let M : IntermediateField ℚ F := (algebraicClosure L F).restrictScalars ℚ
  have hinc : Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ M :=
    trdeg_le_of_injective (IntermediateField.inclusion h)
      (IntermediateField.inclusion h).injective
  have hML : Algebra.trdeg ℚ M = Algebra.trdeg ℚ L := by
    change Algebra.trdeg ℚ (algebraicClosure L F) = Algebra.trdeg ℚ L
    rw [← trdeg_add_eq ℚ L (A := algebraicClosure L F),
      trdeg_eq_zero (R := L) (A := algebraicClosure L F), add_zero]
  exact hinc.trans_eq hML

private lemma isAlgebraic_adjoin_of_subset_image {F : Type*} [Field F] [CharZero F]
    {S : Set F} {T : Set (IntermediateField.adjoin ℚ S)}
    (hS : S ⊆ Subtype.val '' T) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ T) (IntermediateField.adjoin ℚ S) := by
  let K := IntermediateField.adjoin ℚ S
  let K₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ T
  have hK₀ : K₀ = ⊤ := by
    rw [eq_top_iff]
    have hKL : K ≤ K₀.map K.val := IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
      rcases hS hx with ⟨y, hyT, rfl⟩
      exact ⟨y, IntermediateField.subset_adjoin ℚ T hyT, rfl⟩
    intro z _
    rcases hKL z.property with ⟨w, hw, hw_eq⟩
    exact Subtype.val_injective hw_eq ▸ hw
  have : Algebra.IsAlgebraic K₀ K :=
    ⟨fun z ↦ isAlgebraic_algebraMap (⟨z, hK₀ ▸ IntermediateField.mem_top⟩ : K₀)⟩
  have htr : Algebra.trdeg (Algebra.adjoin ℚ T) K = 0 := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    rw [← TauCeti.trdeg_eq_of_isAlgebraic_base (R := Algebra.adjoin ℚ T) (S := K₀) (A := K)]
    exact trdeg_eq_zero
  exact trdeg_eq_zero_iff.mp htr

private lemma trdeg_adjoin_le_cardinalMk {F : Type*} [Field F] [CharZero F] (S : Set F) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) ≤ #S := by
  let K := IntermediateField.adjoin ℚ S
  let S' : Set K :=
      Set.range fun x : S ↦ (⟨x.val, IntermediateField.subset_adjoin ℚ S x.property⟩ : K)
  let _ : Algebra.IsAlgebraic (Algebra.adjoin ℚ S') K :=
    isAlgebraic_adjoin_of_subset_image fun x hx ↦
      ⟨⟨x, IntermediateField.subset_adjoin ℚ S hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  calc Algebra.trdeg ℚ K
    _ ≤ #S' := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ S'
    _ ≤ #S := Cardinal.mk_range_le

private lemma trdeg_adjoin_range_le {F : Type*} [Field F] [CharZero F] {n : ℕ} (v : Fin n → F) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range v)) ≤ n := by
  have h1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range v)) ≤ #(Set.range v) :=
    trdeg_adjoin_le_cardinalMk (Set.range v)
  have h2 : Cardinal.lift.{0} #(Set.range v) ≤ Cardinal.lift #(Fin n) := Cardinal.mk_range_le_lift
  rw [Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast] at h2
  exact h1.trans h2

private lemma algebraicIndependent_of_card_le_trdeg_adjoin
    {F : Type*} [Field F] [CharZero F] {ι : Type*} [Fintype ι] {x : ι → F}
    (hle : (Fintype.card ι : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x))) :
    AlgebraicIndependent ℚ x := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let y : Fin (Fintype.card ι) → F := x ∘ e.symm
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let yK : Fin (Fintype.card ι) → K :=
    fun i ↦ ⟨y i, IntermediateField.subset_adjoin ℚ (Set.range x) ⟨e.symm i, rfl⟩⟩
  let _ : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range yK)) K :=
    isAlgebraic_adjoin_of_subset_image <| by
      rintro _ ⟨i, rfl⟩
      exact ⟨yK (e i), ⟨e i, rfl⟩, by simp [yK, y]⟩
  have hcard : Cardinal.lift #(Fin (Fintype.card ι)) ≤ Cardinal.lift.{0} (Algebra.trdeg ℚ K) := by
    rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
    exact hle
  have htb : IsTranscendenceBasis ℚ yK :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℚ yK hcard
  have hy_ind : AlgebraicIndependent ℚ y :=
    htb.1.map' (f := K.val) Subtype.val_injective
  have hx_eq : x = y ∘ e := by
    ext i
    simp [y]
  rw [hx_eq]
  exact hy_ind.comp e e.injective

private lemma expField_span_le_algebraicClosure {F : Type*} [Field F] [CharZero F]
    (E : AddChar F F) {ι : Type*} [Finite ι] (z : ι → F) {L : IntermediateField ℚ F}
    (hz : ∀ i, IsAlgebraic L (z i)) (hEz : ∀ i, E (z i) ∈ L) :
    E.expField (Submodule.span ℚ (Set.range z)) ≤
      (algebraicClosure L F).restrictScalars ℚ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [E.expField_def, IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨a, ha, rfl⟩)
  · rcases Submodule.mem_span_range_iff_exists_fun ℚ |>.mp hx with ⟨q, rfl⟩
    change _ ∈ algebraicClosure L F
    rw [mem_algebraicClosure_iff]
    have hsum : ∀ s : Finset ι, IsAlgebraic L (∑ i ∈ s, q i • z i) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using isAlgebraic_zero (R := L) (A := F)
      | cons j t _ ih =>
        rw [Finset.sum_cons, Rat.smul_def]
        have hqj : IsAlgebraic L (q j : F) :=
          isAlgebraic_algebraMap (⟨(q j : F), L.algebraMap_mem (q j)⟩ : L)
        exact (hqj.mul (hz j)).add ih
    exact hsum Finset.univ
  · rcases Submodule.mem_span_range_iff_exists_fun ℚ |>.mp ha with ⟨q, rfl⟩
    set d : ℕ := ∏ i : ι, (q i).den
    have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦ (q i).den_pos
    have hex (i : ι) : ∃ m : ℤ, (d : ℚ) * q i = m := by
      rcases Finset.dvd_prod_of_mem (fun j : ι ↦ (q j).den) (Finset.mem_univ i) with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (q i).num, ?_⟩
      calc (d : ℚ) * q i
        _ = (k : ℚ) * (q i * (q i).den) := by dsimp only [d]; rw [hk]; push_cast; ring
        _ = (k : ℚ) * (q i).num := by rw [Rat.mul_den_eq_num]
        _ = ↑((k : ℤ) * (q i).num) := by push_cast; rfl
    choose m hm using hex
    have hda : d • (∑ i : ι, q i • z i) = ∑ i : ι, m i • z i := by
      calc d • (∑ i : ι, q i • z i)
        _ = (d : ℚ) • (∑ i : ι, q i • z i) := (Nat.cast_smul_eq_nsmul ℚ d _).symm
        _ = ∑ i : ι, ((d : ℚ) * q i) • z i := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_smul (d : ℚ) (q i) (z i)
        _ = ∑ i : ι, (m i : ℚ) • z i := Finset.sum_congr rfl fun i _ ↦ by rw [hm i]
        _ = ∑ i : ι, m i • z i :=
          Finset.sum_congr rfl fun i _ ↦ Int.cast_smul_eq_zsmul ℚ (m i) (z i)
    change E _ ∈ algebraicClosure L F
    rw [mem_algebraicClosure_iff]
    refine IsAlgebraic.of_pow hd_pos ?_
    have hsum_prod : ∀ s : Finset ι,
        E (∑ i ∈ s, m i • z i) = ∏ i ∈ s, (E (z i)) ^ (m i) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j t _ ih =>
        rw [Finset.sum_cons, E.map_add_eq_mul, E.map_zsmul_eq_zpow, ih, Finset.prod_cons]
    rw [← E.map_nsmul_eq_pow, hda, hsum_prod Finset.univ]
    have hprodL : ∏ i : ι, (E (z i)) ^ (m i) ∈ L :=
      L.prod_mem fun i _ ↦ zpow_mem (hEz i) (m i)
    exact isAlgebraic_algebraMap (⟨_, hprodL⟩ : L)

private lemma div_ne_ratCast_of_linearIndependent {F : Type*} [Field F] [CharZero F]
    {v : Fin 2 → F} (hv : LinearIndependent ℚ v) (q : ℚ) :
    (q : F) ≠ v 1 / v 0 := by
  intro hq
  have hv0 : v 0 ≠ 0 := hv.ne_zero (0 : Fin 2)
  have hv1_eq : q • v 0 = v 1 := by
    have hdiv : v 1 / v 0 = (q : F) := hq.symm
    rw [div_eq_iff hv0] at hdiv
    rw [Rat.smul_def, hdiv]
  have hpair : LinearIndependent ℚ ![v 0, v 1] := by
    convert hv; ext i; fin_cases i <;> rfl
  exact (LinearIndependent.pair_iff' hv0).mp hpair q hv1_eq

end PrivateHelpers

/-! ### Tuple Transcendence-Degree Characterizations -/

namespace AddChar

section TrdegCharacterization

variable {F : Type*} [Field F] [CharZero F]

/-- Characterization of `AddChar.IsSchanuelExp` in terms of $\mathbb{Q}$-linearly independent
finite tuples $z : \mathrm{Fin}\,n \to F$ and the transcendence degree of
$\mathbb{Q}(z_1, \dots, z_n, E(z_1), \dots, E(z_n))$. -/
theorem isSchanuelExp_iff_trdeg (E : AddChar F F) :
    E.IsSchanuelExp ↔
      ∀ (n : ℕ) (z : Fin n → F), LinearIndependent ℚ z →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i ↦ E (z i)))) := by
  classical
  rw [isSchanuelExp_iff]
  have htrdeg_eq : ∀ {n : ℕ} (z : Fin n → F),
      Algebra.trdeg ℚ (E.expField (Submodule.span ℚ (Set.range z))) =
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i ↦ E (z i)))) := by
    intro n z
    let L := IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i ↦ E (z i)))
    have hLK : L ≤ E.expField (Submodule.span ℚ (Set.range z)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact E.mem_expField_of_mem (Submodule.subset_span ⟨i, rfl⟩)
      · exact E.apply_mem_expField_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    refine le_antisymm ?_
      (trdeg_le_of_injective (IntermediateField.inclusion hLK)
        (IntermediateField.inclusion hLK).injective)
    refine trdeg_le_of_le_algebraicClosure (expField_span_le_algebraicClosure E z ?_ ?_)
    · intro i
      exact isAlgebraic_algebraMap
        (⟨z i, IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩ : L)
    · intro i
      exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)
  constructor
  · intro hE n z hz
    let A : Submodule ℚ F := Submodule.span ℚ (Set.range z)
    have hA_fg : A.FG := Submodule.fg_span (Set.finite_range z)
    have h0 := hE ⟨A, hA_fg⟩
    rw [zilberPredim_def, sub_nonneg, Int.ofNat_le, ← Nat.cast_le (α := Cardinal),
      E.cast_expTrdegNat, Submodule.cast_fgDimNat] at h0
    have hdim : Module.rank ℚ A = (n : Cardinal) := by
      have : Module.Finite ℚ A := Module.Finite.iff_fg.mpr hA_fg
      rw [← Module.finrank_eq_rank ℚ A, finrank_span_eq_card hz, Fintype.card_fin]
    rw [← htrdeg_eq z, ← hdim]
    exact h0
  · intro htuple A
    have : Module.Finite ℚ A.val := Module.Finite.iff_fg.mpr A.property
    let n := Module.finrank ℚ A.val
    let b : Module.Basis (Fin n) ℚ A.val := Module.finBasis ℚ A.val
    let z : Fin n → F := fun i ↦ (b i : F)
    have hz_li : LinearIndependent ℚ z :=
      b.linearIndependent.map' A.val.subtype A.val.ker_subtype
    have hspan_eq : Submodule.span ℚ (Set.range z) = A.val := by
      calc Submodule.span ℚ (Set.range z)
        _ = (Submodule.span ℚ (Set.range b)).map A.val.subtype := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
        _ = (⊤ : Submodule ℚ A.val).map A.val.subtype := by rw [b.span_eq]
        _ = A.val := by simp
    rw [zilberPredim_def, sub_nonneg, Int.ofNat_le, ← Nat.cast_le (α := Cardinal),
      E.cast_expTrdegNat, Submodule.cast_fgDimNat, ← Module.finrank_eq_rank ℚ A.val]
    change (n : Cardinal) ≤ Algebra.trdeg ℚ (E.expField A.val)
    rw [← hspan_eq, htrdeg_eq z]
    exact htuple n z hz_li

end TrdegCharacterization

end AddChar

namespace Complex

/-- Classical formulation of Schanuel's conjecture on $\mathbb{C}$: for every $\mathbb{Q}$-linearly
independent tuple $z : \mathrm{Fin}\,n \to \mathbb{C}$, the field
$\mathbb{Q}(z_1, \dots, z_n, \exp(z_1), \dots, \exp(z_n))$ has transcendence degree at least $n$
over $\mathbb{Q}$. -/
theorem schanuelConjecture_iff_trdeg :
    SchanuelConjecture ↔
      ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range z ∪ Set.range (fun i ↦ Complex.exp (z i)))) := by
  rw [schanuelConjecture_iff, expAddChar.isSchanuelExp_iff_trdeg]
  rfl

end Complex

/-! ### Consequences of Schanuel's Inequality and Conditional Independence of $e$ and $\pi$ -/

namespace AddChar

section SchanuelConsequences

variable {F : Type*} [Field F] [CharZero F]

/-- Permanence of transcendence degree on subspaces of $\mathcal{L}_E$: if $E$ satisfies
`AddChar.IsSchanuelExp` and $A \le F$ is a finitely generated $\mathbb{Q}$-subspace contained in
`E.algebraicLogs`, then $\dim_{\mathbb{Q}} A \le \mathrm{trdeg}_{\mathbb{Q}}\,\mathbb{Q}(A)$. -/
theorem IsSchanuelExp.fgDimNat_le_trdeg_adjoin_of_subset_algebraicLogs {E : AddChar F F}
    (hE : E.IsSchanuelExp) (A : {A : Submodule ℚ F // A.FG})
    (hsub : (A.val : Set F) ⊆ E.algebraicLogs) :
    (Submodule.fgDimNat A : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (A.val : Set F)) := by
  have h0 := isSchanuelExp_iff.mp hE A
  rw [zilberPredim_def, sub_nonneg, Int.ofNat_le, ← Nat.cast_le (α := Cardinal),
    E.cast_expTrdegNat] at h0
  let L := IntermediateField.adjoin ℚ (A.val : Set F)
  have hle : E.expField A.val ≤ (algebraicClosure L F).restrictScalars ℚ := by
    rw [E.expField_def, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨a, ha, rfl⟩)
    · change x ∈ algebraicClosure L F
      rw [mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩ : L)
    · change E a ∈ algebraicClosure L F
      rw [mem_algebraicClosure_iff]
      exact (mem_algebraicLogs.mp (hsub ha)).tower_top L
  exact h0.trans (trdeg_le_of_le_algebraicClosure hle)

/-- **Strong Baker theorem from Schanuel (over $\mathbb{Q}$)**: if $E$ satisfies
`AddChar.IsSchanuelExp`, then every $\mathbb{Q}$-linearly independent finite family in
`E.algebraicLogs` is algebraically independent over $\mathbb{Q}$. -/
theorem IsSchanuelExp.algebraicIndependent_rat_of_mem_algebraicLogs {E : AddChar F F}
    (hE : E.IsSchanuelExp) {ι : Type*} [Finite ι] {l : ι → F}
    (hl : ∀ i, l i ∈ E.algebraicLogs) (hli : LinearIndependent ℚ l) :
    AlgebraicIndependent ℚ l := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let A : Submodule ℚ F := Submodule.span ℚ (Set.range l)
  have hA_fg : A.FG := Submodule.fg_span (Set.finite_range l)
  have hsub : (A : Set F) ⊆ E.algebraicLogs := by
    change A ≤ E.algebraicLogs
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hl i
  have hdim_le := hE.fgDimNat_le_trdeg_adjoin_of_subset_algebraicLogs ⟨A, hA_fg⟩ hsub
  have hdim_eq : Submodule.fgDimNat ⟨A, hA_fg⟩ = Fintype.card ι := by
    change Module.finrank ℚ A = Fintype.card ι
    exact finrank_span_eq_card hli
  let K_range := IntermediateField.adjoin ℚ (Set.range l)
  have hadj_le : IntermediateField.adjoin ℚ (A : Set F) ≤ K_range := by
    rw [IntermediateField.adjoin_le_iff]
    change A ≤ K_range.toSubalgebra.toSubmodule
    rw [Submodule.span_le]
    exact IntermediateField.subset_adjoin ℚ (Set.range l)
  have htr_le : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg ℚ K_range := by
    rw [← hdim_eq]
    exact hdim_le.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hadj_le)
        (IntermediateField.inclusion hadj_le).injective)
  exact algebraicIndependent_of_card_le_trdeg_adjoin htr_le

/-- **Strong Baker theorem from Schanuel (over $\overline{\mathbb{Q}}_F$)**: if $E$ satisfies
`AddChar.IsSchanuelExp`, then every $\mathbb{Q}$-linearly independent finite family in
`E.algebraicLogs` is algebraically independent over `integralClosure ℚ F`. -/
theorem IsSchanuelExp.algebraicIndependent_integralClosure_of_mem_algebraicLogs
    {E : AddChar F F} (hE : E.IsSchanuelExp) {ι : Type*} [Finite ι] {l : ι → F}
    (hl : ∀ i, l i ∈ E.algebraicLogs) (hli : LinearIndependent ℚ l) :
    AlgebraicIndependent (integralClosure ℚ F) l :=
  (hE.algebraicIndependent_rat_of_mem_algebraicLogs hl hli).integralClosure

/-- Schanuel's inequality `AddChar.IsSchanuelExp` implies Baker's inhomogeneous linear-logarithm
property `AddChar.IsInhomogeneousBaker`. -/
theorem IsSchanuelExp.isInhomogeneousBaker {E : AddChar F F}
    (hE : E.IsSchanuelExp) : E.IsInhomogeneousBaker := by
  rw [isInhomogeneousBaker_iff]
  intro n l hl hli
  have hind := hE.algebraicIndependent_integralClosure_of_mem_algebraicLogs hl hli
  refine Fintype.linearIndependent_iff.mpr fun c hc o ↦ ?_
  let p : MvPolynomial (Fin n) (integralClosure ℚ F) :=
    MvPolynomial.C (c none) + ∑ i : Fin n, MvPolynomial.C (c (some i)) * MvPolynomial.X i
  have hp_eval : MvPolynomial.aeval l p = 0 := by
    dsimp only [p]
    rw [map_add, MvPolynomial.aeval_C, map_sum]
    have hsum_eq : (c none : F) +
        ∑ i : Fin n, (MvPolynomial.aeval l) (MvPolynomial.C (c (some i)) * MvPolynomial.X i) =
        ∑ o : Option (Fin n), c o • Option.elim o (1 : F) l := by
      rw [Fintype.sum_option]
      simp [Subalgebra.smul_def, Algebra.algebraMap_eq_smul_one]
    change (c none : F) + _ = 0
    rw [hsum_eq, hc]
  have hp0 : p = 0 := algebraicIndependent_iff.mp hind p hp_eval
  have hc_none : c none = 0 := by
    let ev0 : MvPolynomial (Fin n) (integralClosure ℚ F) →ₐ[integralClosure ℚ F]
        integralClosure ℚ F := MvPolynomial.aeval 0
    have hev : ev0 p = c none := by
      dsimp only [p, ev0]
      simp
    rw [hp0, map_zero] at hev
    exact hev.symm
  cases o with
  | none => exact hc_none
  | some j =>
    classical
    let evj : MvPolynomial (Fin n) (integralClosure ℚ F) →ₐ[integralClosure ℚ F]
        integralClosure ℚ F := MvPolynomial.aeval (Pi.single j 1)
    have hev : evj p = c (some j) := by
      dsimp only [p, evj]
      rw [map_add, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hc_none,
        zero_add, map_sum]
      simp [Pi.single_apply]
    rw [hp0, map_zero] at hev
    exact hev.symm

/-- Schanuel's inequality `AddChar.IsSchanuelExp` implies Baker's homogeneous linear-logarithm
property `AddChar.IsHomogeneousBaker`. -/
theorem IsSchanuelExp.isHomogeneousBaker {E : AddChar F F}
    (hE : E.IsSchanuelExp) : E.IsHomogeneousBaker :=
  hE.isInhomogeneousBaker.isHomogeneousBaker

/-- **Lindemann–Weierstrass theorem from Schanuel (over $\mathbb{Q}$)**: if $E$ satisfies
`AddChar.IsSchanuelExp`, then for every $\mathbb{Q}$-linearly independent finite family $\alpha$ of
elements algebraic over $\mathbb{Q}$, the exponential family $i \mapsto E(\alpha_i)$ is
algebraically independent over $\mathbb{Q}$. -/
theorem IsSchanuelExp.algebraicIndependent_apply_of_isAlgebraic {E : AddChar F F}
    (hE : E.IsSchanuelExp) {ι : Type*} [Finite ι] {α : ι → F}
    (hα : ∀ i, IsAlgebraic ℚ (α i)) (hli : LinearIndependent ℚ α) :
    AlgebraicIndependent ℚ (fun i ↦ E (α i)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let A : Submodule ℚ F := Submodule.span ℚ (Set.range α)
  have hA_fg : A.FG := Submodule.fg_span (Set.finite_range α)
  have h0 := isSchanuelExp_iff.mp hE ⟨A, hA_fg⟩
  rw [zilberPredim_def, sub_nonneg, Int.ofNat_le, ← Nat.cast_le (α := Cardinal),
    E.cast_expTrdegNat, Submodule.cast_fgDimNat] at h0
  have hdim : Module.rank ℚ A = (Fintype.card ι : Cardinal) := by
    have : Module.Finite ℚ A := Module.Finite.iff_fg.mpr hA_fg
    rw [← Module.finrank_eq_rank ℚ A, finrank_span_eq_card hli]
  let L := IntermediateField.adjoin ℚ (Set.range fun i : ι ↦ E (α i))
  have hle : E.expField A ≤ (algebraicClosure L F).restrictScalars ℚ :=
    expField_span_le_algebraicClosure E α (fun i ↦ (hα i).tower_top L)
      (fun i ↦ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
  have htr_le : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg ℚ L := by
    rw [← hdim]
    exact h0.trans (trdeg_le_of_le_algebraicClosure hle)
  exact algebraicIndependent_of_card_le_trdeg_adjoin htr_le

/-- **Lindemann–Weierstrass theorem from Schanuel (over $\overline{\mathbb{Q}}_F$)**: if $E$
satisfies `AddChar.IsSchanuelExp`, then for every $\mathbb{Q}$-linearly independent finite family
$\alpha$ of elements algebraic over $\mathbb{Q}$, the exponential family $i \mapsto E(\alpha_i)$ is
algebraically independent over `integralClosure ℚ F`. -/
theorem IsSchanuelExp.algebraicIndependent_integralClosure_apply_of_isAlgebraic
    {E : AddChar F F} (hE : E.IsSchanuelExp) {ι : Type*} [Finite ι] {α : ι → F}
    (hα : ∀ i, IsAlgebraic ℚ (α i)) (hli : LinearIndependent ℚ α) :
    AlgebraicIndependent (integralClosure ℚ F) (fun i ↦ E (α i)) :=
  (hE.algebraicIndependent_apply_of_isAlgebraic hα hli).integralClosure

private lemma isAlgebraic_of_mem_span_one_pair {α β : F} (hα : ∀ q : ℚ, (q : F) ≠ α)
    (hα_mem : α ∈ Submodule.span ℚ (Set.range ![(1 : F), β]))
    (hαβ_mem : α * β ∈ Submodule.span ℚ (Set.range ![(1 : F), β])) :
    IsAlgebraic ℚ β := by
  have hmem : ∀ t ∈ Submodule.span ℚ (Set.range ![(1 : F), β]),
      ∃ r₀ r₁ : ℚ, t = (r₀ : F) + (r₁ : F) * β := by
    intro t ht
    rcases Submodule.mem_span_range_iff_exists_fun ℚ |>.mp ht with ⟨r, rfl⟩
    exact ⟨r 0, r 1, by simp [Fin.sum_univ_two, Rat.smul_def]⟩
  rcases hmem α hα_mem with ⟨r₀, r₁, hrα⟩
  rcases hmem (α * β) hαβ_mem with ⟨s₀, s₁, hsαβ⟩
  have hr₁_ne : r₁ ≠ 0 := fun hr₁ ↦
    hα r₀ (by rw [hr₁, Rat.cast_zero, zero_mul, add_zero] at hrα; exact hrα.symm)
  let p : Polynomial ℚ :=
    Polynomial.C r₁ * Polynomial.X ^ 2 + Polynomial.C (r₀ - s₁) * Polynomial.X - Polynomial.C s₀
  refine ⟨p, fun hp0 ↦ hr₁_ne (by simpa [p] using congrArg (·.coeff 2) hp0), ?_⟩
  simp only [p, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
  have hrel : (r₀ : F) * β + (r₁ : F) * β ^ 2 = (s₀ : F) + (s₁ : F) * β := by
    calc (r₀ : F) * β + (r₁ : F) * β ^ 2 = ((r₀ : F) + (r₁ : F) * β) * β := by ring
      _ = (s₀ : F) + (s₁ : F) * β := by rw [← hrα, hsαβ]
  linear_combination hrel

private lemma four_exp_dim_contradiction
    {u α β : F} (hu : u ≠ 0) (hα : ∀ q : ℚ, (q : F) ≠ α) (hβ : ∀ q : ℚ, (q : F) ≠ β)
    (htr : (Submodule.fgDimNat ⟨Submodule.span ℚ (Set.range ![u, u * β, u * α, u * α * β]),
      Submodule.fg_span (Set.finite_range _)⟩ : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Submodule.span ℚ (Set.range ![u, u * β, u * α, u * α * β]) : Set F))) :
    False := by
  classical
  let w : Fin 4 → F := ![1, β, α, α * β]
  have hz_eq : (fun i ↦ u * w i) = ![u, u * β, u * α, u * α * β] := by
    ext i; fin_cases i <;> simp [w, mul_assoc]
  let B : Submodule ℚ F := Submodule.span ℚ (Set.range w)
  let A : Submodule ℚ F := Submodule.span ℚ (Set.range ![u, u * β, u * α, u * α * β])
  have hB_fg : B.FG := Submodule.fg_span (Set.finite_range w)
  have hA_fg : A.FG := Submodule.fg_span (Set.finite_range ![u, u * β, u * α, u * α * β])
  have : Module.Finite ℚ B := Module.Finite.iff_fg.mpr hB_fg
  have : Module.Finite ℚ A := Module.Finite.iff_fg.mpr hA_fg
  let mulU : F ≃ₗ[ℚ] F :=
    { toFun := (u * ·), invFun := (u⁻¹ * ·), map_add' := mul_add u,
      map_smul' := fun q t ↦ by rw [Rat.smul_def, Rat.smul_def, RingHom.id_apply]; ring,
      left_inv := inv_mul_cancel_left₀ hu, right_inv := mul_inv_cancel_left₀ hu }
  have hAB : B.map (mulU : F →ₗ[ℚ] F) = A := by
    dsimp only [A, B]; rw [← hz_eq, Submodule.map_span, ← Set.range_comp]; rfl
  have hdim_eq : Submodule.fgDimNat ⟨A, hA_fg⟩ = Module.finrank ℚ B := by
    change Module.finrank ℚ A = Module.finrank ℚ B
    rw [← hAB]; exact (mulU.submoduleMap B).finrank_eq.symm
  have hli_1β : LinearIndependent ℚ ![1, β] :=
    (LinearIndependent.pair_iff' one_ne_zero).mpr fun q hq ↦ hβ q (by simpa [Rat.smul_def] using hq)
  let B₀ : Submodule ℚ F := Submodule.span ℚ (Set.range ![(1 : F), β])
  have hB₀_le : B₀ ≤ B := Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩])
  have hfinB₀ : Module.finrank ℚ B₀ = 2 := by rw [finrank_span_eq_card hli_1β, Fintype.card_fin]
  have h2_le : 2 ≤ Module.finrank ℚ B := hfinB₀ ▸ Submodule.finrank_mono hB₀_le
  have hle_4 : Module.finrank ℚ B ≤ 4 := by
    have hrange : LinearMap.range (Fintype.linearCombination ℚ w) = B :=
      Fintype.range_linearCombination ℚ w
    rw [← hrange]
    exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fin_fun ℚ)
  by_cases h4 : Module.finrank ℚ B = 4
  · let K₃ := IntermediateField.adjoin ℚ (Set.range ![u, α, β])
    have hA_le_K₃ : IntermediateField.adjoin ℚ (A : Set F) ≤ K₃ := by
      rw [IntermediateField.adjoin_le_iff]
      change A ≤ K₃.toSubalgebra.toSubmodule
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have huK : u ∈ K₃ := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
      have hαK : α ∈ K₃ := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
      have hβK : β ∈ K₃ := IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
      fin_cases i
      exacts [huK, K₃.mul_mem huK hβK, K₃.mul_mem huK hαK, K₃.mul_mem (K₃.mul_mem huK hαK) hβK]
    have htr_le : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (A : Set F)) ≤ 3 :=
      (trdeg_le_of_injective (IntermediateField.inclusion hA_le_K₃)
        (IntermediateField.inclusion hA_le_K₃).injective).trans (trdeg_adjoin_range_le ![u, α, β])
    have h4_le : (4 : Cardinal) ≤ 3 := by
      have htr' := htr; rw [hdim_eq, h4] at htr'
      exact (by simpa using htr' : (4 : Cardinal) ≤ _).trans htr_le
    norm_cast at h4_le
  · have hnot_li : ¬ LinearIndependent ℚ w := fun hli ↦
      h4 (by simpa [B, Fintype.card_fin] using finrank_span_eq_card hli)
    rcases Fintype.not_linearIndependent_iff.mp hnot_li with ⟨q, hq_sum, i₀, hqi₀⟩
    have hsum_eq : (q 0 : F) + (q 1 : F) * β + ((q 2 : F) + (q 3 : F) * β) * α = 0 := by
      have hs : q 0 • (1 : F) + q 1 • β + q 2 • α + q 3 • (α * β) = 0 := by
        simpa [Fin.sum_univ_four, w, add_assoc] using hq_sum
      simp only [Rat.smul_def] at hs; linear_combination hs
    have hlin_zero : ∀ a b : ℚ, (a : F) + (b : F) * β = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
      by_cases hb0 : b = 0
      · rw [hb0, Rat.cast_zero, zero_mul, add_zero] at hab; exact ⟨Rat.cast_eq_zero.mp hab, hb0⟩
      · refine False.elim (hβ (-a / b) ?_)
        push_cast; rw [div_eq_iff (Rat.cast_ne_zero.mpr hb0)]; linear_combination -hab
    have hdenom_ne : (q 2 : F) + (q 3 : F) * β ≠ 0 := fun h0 ↦ by
      have hq23 := hlin_zero (q 2) (q 3) h0
      have hq01 := hlin_zero (q 0) (q 1) (by simpa [h0] using hsum_eq)
      fin_cases i₀ <;> [exact hqi₀ hq01.1; exact hqi₀ hq01.2; exact hqi₀ hq23.1; exact hqi₀ hq23.2]
    have hα_eq : α = -((q 0 : F) + (q 1 : F) * β) / ((q 2 : F) + (q 3 : F) * β) := by
      rw [eq_div_iff hdenom_ne]; linear_combination hsum_eq
    let K₂ := IntermediateField.adjoin ℚ (Set.range ![u, β])
    have huK₂ : u ∈ K₂ := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hβK₂ : β ∈ K₂ := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have hαK₂ : α ∈ K₂ := hα_eq ▸ K₂.div_mem
      (K₂.neg_mem (K₂.add_mem (K₂.algebraMap_mem _) (K₂.mul_mem (K₂.algebraMap_mem _) hβK₂)))
      (K₂.add_mem (K₂.algebraMap_mem _) (K₂.mul_mem (K₂.algebraMap_mem _) hβK₂))
    have hA_le_K₂ : IntermediateField.adjoin ℚ (A : Set F) ≤ K₂ := by
      rw [IntermediateField.adjoin_le_iff]
      change A ≤ K₂.toSubalgebra.toSubmodule
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩; fin_cases i
      exacts [huK₂, K₂.mul_mem huK₂ hβK₂, K₂.mul_mem huK₂ hαK₂,
        K₂.mul_mem (K₂.mul_mem huK₂ hαK₂) hβK₂]
    have htrA_K₂ : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (A : Set F)) ≤ Algebra.trdeg ℚ K₂ :=
      trdeg_le_of_injective (IntermediateField.inclusion hA_le_K₂)
        (IntermediateField.inclusion hA_le_K₂).injective
    by_cases h3 : Module.finrank ℚ B = 3
    · have h3_le : (3 : Cardinal) ≤ 2 := by
        have htr' := htr; rw [hdim_eq, h3] at htr'
        exact (by simpa using htr' : (3 : Cardinal) ≤ _).trans
          (htrA_K₂.trans (by simpa using trdeg_adjoin_range_le ![u, β]))
      norm_cast at h3_le
    · have h2 : Module.finrank ℚ B = 2 := by omega
      have hB₀_eq : B₀ = B := Submodule.eq_of_le_of_finrank_eq hB₀_le (hfinB₀.trans h2.symm)
      have hβ_alg : IsAlgebraic ℚ β := isAlgebraic_of_mem_span_one_pair hα
        (by rw [show Submodule.span ℚ (Set.range ![(1 : F), β]) = B from hB₀_eq]
            exact Submodule.subset_span ⟨2, rfl⟩)
        (by rw [show Submodule.span ℚ (Set.range ![(1 : F), β]) = B from hB₀_eq]
            exact Submodule.subset_span ⟨3, rfl⟩)
      let K₁ := IntermediateField.adjoin ℚ (Set.range ![u])
      have hK₂_le : K₂ ≤ (algebraicClosure K₁ F).restrictScalars ℚ := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩; fin_cases i
        · exact mem_algebraicClosure_iff.mpr
            (isAlgebraic_algebraMap (⟨u, IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩ : K₁))
        · exact mem_algebraicClosure_iff.mpr (hβ_alg.tower_top K₁)
      have h2_le_1 : (2 : Cardinal) ≤ 1 := by
        have htr' := htr; rw [hdim_eq, h2] at htr'
        exact (by simpa using htr' : (2 : Cardinal) ≤ _).trans
          (htrA_K₂.trans ((trdeg_le_of_le_algebraicClosure hK₂_le).trans
            (by simpa using trdeg_adjoin_range_le ![u])))
      norm_cast at h2_le_1

/-- **Four exponentials property from Schanuel**: every Schanuel exponential character $E : F \to F$
satisfies the four exponentials property $(2 \times 2)$. -/
theorem IsSchanuelExp.hasFourExponentials {E : AddChar F F}
    (hE : E.IsSchanuelExp) : E.HasFourExponentials := by
  rw [hasFourExponentials_iff, hasMatrixExponentials_iff_not_forall_mem_algebraicLogs]
  intro x y hx hy hall
  have hx0_ne : x 0 ≠ 0 := hx.ne_zero (0 : Fin 2)
  have hy0_ne : y 0 ≠ 0 := hy.ne_zero (0 : Fin 2)
  let u : F := x 0 * y 0
  have hu_ne : u ≠ 0 := mul_ne_zero hx0_ne hy0_ne
  let α : F := x 1 / x 0
  let β : F := y 1 / y 0
  have hα_irr : ∀ q : ℚ, (q : F) ≠ α := div_ne_ratCast_of_linearIndependent hx
  have hβ_irr : ∀ q : ℚ, (q : F) ≠ β := div_ne_ratCast_of_linearIndependent hy
  have hub_eq : u * β = x 0 * y 1 := by
    dsimp only [u, β]; rw [mul_assoc, mul_div_cancel₀ _ hy0_ne]
  have hua_eq : u * α = x 1 * y 0 := by
    dsimp only [u, α]; rw [mul_right_comm, mul_div_cancel₀ _ hx0_ne]
  have huab_eq : u * α * β = x 1 * y 1 := by
    rw [hua_eq]; dsimp only [β]; rw [mul_assoc, mul_div_cancel₀ _ hy0_ne]
  let A : Submodule ℚ F := Submodule.span ℚ (Set.range ![u, u * β, u * α, u * α * β])
  have hA_fg : A.FG := Submodule.fg_span (Set.finite_range _)
  have hsub : (A : Set F) ⊆ E.algebraicLogs := by
    change A ≤ E.algebraicLogs
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hall 0 0
    · change u * β ∈ E.algebraicLogs; rw [hub_eq]; exact hall 0 1
    · change u * α ∈ E.algebraicLogs; rw [hua_eq]; exact hall 1 0
    · change u * α * β ∈ E.algebraicLogs; rw [huab_eq]; exact hall 1 1
  exact four_exp_dim_contradiction hu_ne hα_irr hβ_irr
    (hE.fgDimNat_le_trdeg_adjoin_of_subset_algebraicLogs ⟨A, hA_fg⟩ hsub)

/-- Every Schanuel exponential character $E : F \to F$ satisfies the six exponentials property
$(2 \times 3)$. -/
theorem IsSchanuelExp.hasSixExponentials {E : AddChar F F}
    (hE : E.IsSchanuelExp) : E.HasSixExponentials :=
  hE.hasFourExponentials.hasSixExponentials

/-- Every Schanuel exponential character $E : F \to F$ satisfies the rectangular
$(r \times c)$-exponentials property for all $r \ge 2$ and $c \ge 2$. -/
theorem IsSchanuelExp.hasMatrixExponentials_of_two_le {E : AddChar F F}
    (hE : E.IsSchanuelExp) {r c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c) :
    E.HasMatrixExponentials r c :=
  (hasFourExponentials_iff.mp hE.hasFourExponentials).mono hr hc

end SchanuelConsequences

section FreeWitnesses

/-- Positive `[Nontrivial]` witness: `AddChar.freeSchanuelExp` on `AddChar.FreeExpField` satisfies
Baker's inhomogeneous linear-logarithm property unconditionally. -/
theorem isInhomogeneousBaker_freeSchanuelExp : freeSchanuelExp.IsInhomogeneousBaker :=
  isSchanuelExp_freeSchanuelExp.isInhomogeneousBaker

/-- Positive `[Nontrivial]` witness: `AddChar.freeSchanuelExp` on `AddChar.FreeExpField` satisfies
Baker's homogeneous linear-logarithm property unconditionally. -/
theorem isHomogeneousBaker_freeSchanuelExp : freeSchanuelExp.IsHomogeneousBaker :=
  isSchanuelExp_freeSchanuelExp.isHomogeneousBaker

/-- Positive `[Nontrivial]` witness: `AddChar.freeSchanuelExp` on `AddChar.FreeExpField` satisfies
the four exponentials property $(2 \times 2)$ unconditionally. -/
theorem hasFourExponentials_freeSchanuelExp : freeSchanuelExp.HasFourExponentials :=
  isSchanuelExp_freeSchanuelExp.hasFourExponentials

/-- Positive `[Nontrivial]` witness: `AddChar.freeSchanuelExp` on `AddChar.FreeExpField` satisfies
the six exponentials property $(2 \times 3)$ unconditionally. -/
theorem hasSixExponentials_freeSchanuelExp : freeSchanuelExp.HasSixExponentials :=
  isSchanuelExp_freeSchanuelExp.hasSixExponentials

/-- Positive `[Nontrivial]` witness: `AddChar.freeSchanuelExp` on `AddChar.FreeExpField` satisfies
every $(r \times c)$-exponentials property for $r \ge 2$ and $c \ge 2$ unconditionally. -/
theorem hasMatrixExponentials_freeSchanuelExp_of_two_le {r c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c) :
    freeSchanuelExp.HasMatrixExponentials r c :=
  isSchanuelExp_freeSchanuelExp.hasMatrixExponentials_of_two_le hr hc

end FreeWitnesses

end AddChar

namespace Complex

/-- Under `Complex.SchanuelConjecture`, $(\exp(1), \pi)$ is algebraically independent over
$\mathbb{Q}$ in $\mathbb{C}$. -/
theorem SchanuelConjecture.algebraicIndependent_rat_exp_one_pi
    (hS : SchanuelConjecture) :
    AlgebraicIndependent ℚ ![Complex.exp 1, (Real.pi : ℂ)] := by
  classical
  let v : Fin 2 → ℂ := ![(1 : ℂ), (Real.pi : ℂ) * Complex.I]
  have hv_li : LinearIndependent ℚ v := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro q hq
    have him := congrArg Complex.im hq
    simp only [Rat.smul_def, mul_one, Complex.ratCast_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, zero_mul, add_zero] at him
    exact Real.pi_ne_zero him.symm
  have h0 := (schanuelConjecture_iff_trdeg.mp hS) 2 v hv_li
  let K := IntermediateField.adjoin ℚ (Set.range v ∪ Set.range (fun i ↦ Complex.exp (v i)))
  let L := IntermediateField.adjoin ℚ (Set.range ![Complex.exp 1, (Real.pi : ℂ)])
  have heL : Complex.exp 1 ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hpiL : (Real.pi : ℂ) ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hI_alg : IsAlgebraic L Complex.I := by
    have hQ : IsAlgebraic ℚ Complex.I := by
      refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp⟩
      intro hp
      have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hp
      simp at hc
    exact hQ.tower_top L
  have hKL : K ≤ (algebraicClosure L ℂ).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact mem_algebraicClosure_iff.mpr isAlgebraic_one
      · exact mem_algebraicClosure_iff.mpr
          ((isAlgebraic_algebraMap (⟨(Real.pi : ℂ), hpiL⟩ : L)).mul hI_alg)
    · fin_cases i
      · exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨Complex.exp 1, heL⟩ : L))
      · change Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ algebraicClosure L ℂ
        rw [Complex.exp_pi_mul_I, mem_algebraicClosure_iff]
        exact isAlgebraic_one.neg
  have htr_le : (2 : Cardinal) ≤ Algebra.trdeg ℚ L :=
    h0.trans (trdeg_le_of_le_algebraicClosure hKL)
  exact algebraicIndependent_of_card_le_trdeg_adjoin (by simpa using htr_le)

/-- Under `Complex.SchanuelConjecture`, $(\exp(1), \pi)$ is algebraically independent over
`integralClosure ℚ ℂ` in $\mathbb{C}$. -/
theorem SchanuelConjecture.algebraicIndependent_integralClosure_exp_one_pi
    (hS : SchanuelConjecture) :
    AlgebraicIndependent (integralClosure ℚ ℂ) ![Complex.exp 1, (Real.pi : ℂ)] :=
  hS.algebraicIndependent_rat_exp_one_pi.integralClosure

/-- Under `Complex.SchanuelConjecture`, $(e, \pi)$ is algebraically independent over $\mathbb{Q}$
in $\mathbb{R}$. -/
theorem SchanuelConjecture.algebraicIndependent_real_exp_one_pi
    (hS : SchanuelConjecture) :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] := by
  let j : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hcomp : j ∘ ![Real.exp 1, Real.pi] = ![Complex.exp 1, (Real.pi : ℂ)] := by
    ext i
    fin_cases i
    · change ((Real.exp 1 : ℝ) : ℂ) = Complex.exp 1
      rw [Complex.ofReal_exp, Complex.ofReal_one]
    · rfl
  exact (hcomp ▸ hS.algebraicIndependent_rat_exp_one_pi).of_comp j

private lemma transcendental_of_algebraicIndependent_mvPoly {v : Fin 2 → ℝ}
    (hv : AlgebraicIndependent ℚ v) (P : MvPolynomial (Fin 2) ℚ) (c : Polynomial ℚ)
    (hP : MvPolynomial.aeval ![Polynomial.X, c] P = Polynomial.X) :
    Transcendental ℚ (MvPolynomial.aeval v P) := by
  rintro ⟨p, hp0, hp⟩
  let Q : MvPolynomial (Fin 2) ℚ := p.aeval P
  have hQ_eval : MvPolynomial.aeval v Q = 0 := by
    dsimp only [Q]; rw [← Polynomial.aeval_algHom_apply]; exact hp
  have hQ0 : Q = 0 := algebraicIndependent_iff.mp hv Q hQ_eval
  have hev : MvPolynomial.aeval ![Polynomial.X, c] Q = p := by
    dsimp only [Q]; rw [← Polynomial.aeval_algHom_apply, hP, Polynomial.aeval_X_left_apply]
  rw [hQ0, map_zero] at hev
  exact hp0 hev.symm

/-- Under `Complex.SchanuelConjecture`, $e + \pi \in \mathbb{R}$ is transcendental over
$\mathbb{Q}$. -/
theorem SchanuelConjecture.transcendental_rat_exp_one_add_pi
    (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.exp 1 + Real.pi) := by
  have htr := transcendental_of_algebraicIndependent_mvPoly
    hS.algebraicIndependent_real_exp_one_pi
    (MvPolynomial.X 0 + MvPolynomial.X 1) 0 (by simp)
  rwa [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at htr

/-- Under `Complex.SchanuelConjecture`, $e \cdot \pi \in \mathbb{R}$ is transcendental over
$\mathbb{Q}$. -/
theorem SchanuelConjecture.transcendental_rat_exp_one_mul_pi
    (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.exp 1 * Real.pi) := by
  have htr := transcendental_of_algebraicIndependent_mvPoly
    hS.algebraicIndependent_real_exp_one_pi
    (MvPolynomial.X 0 * MvPolynomial.X 1) 1 (by simp)
  rwa [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at htr

end Complex
