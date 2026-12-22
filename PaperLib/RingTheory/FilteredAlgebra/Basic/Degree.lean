module

public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive

/-!
# Filtration Degree, Leading Symbols, and Homogeneous Initial Left Ideals

Building on `PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive`, this module develops the
`WithBot ℕ`-valued filtration degree function `Algebra.Filtration.degree`, leading homogeneous
symbols `Algebra.Filtration.leadingSymbol`, and homogeneous initial left ideals
`Algebra.Filtration.initialIdeal` for an increasing `ℕ`-indexed `R`-algebra filtration
`F : ℕ → Submodule R A` satisfying `[IsRingFiltration F (Algebra.Filtration.prev F)]`:

1. **Unconditional nontriviality and degree characterizations**:
   `nontrivial_associatedGraded_iff`, `instNontrivialAssociatedGraded`, `degree`, `degree_zero`,
   `degree_eq_coe_iff`, `degree_one`, `leadingSymbol`, `leadingSymbol_zero`, and
   `leadingSymbol_of_degree_eq_coe`.
2. **Homogeneous initial left ideals**:
   `initialIdeal F I : Ideal (AssociatedGraded F)`, membership characterization
   `mem_initialIdeal_iff`, `symbol_mem_initialIdeal`, and monotonicity `initialIdeal_mono`.
3. **Exhaustive degree calculus**:
   under `[IsExhaustive F]`, exact vanishing characterizations `degree_eq_bot_iff` and
   `leadingSymbol_eq_zero_iff`, filtration-step characterization `degree_le_coe_iff`, sign
   invariance `degree_neg`, ultrametric inequality `degree_add_le`, and multiplicative
   subadditivity `degree_mul_le`.

## Main declarations

- `Algebra.Filtration.nontrivial_associatedGraded_iff`,
  `Algebra.Filtration.instNontrivialAssociatedGraded`.
- `Algebra.Filtration.degree`, `Algebra.Filtration.degree_eq_coe_iff`,
  `Algebra.Filtration.degree_one`.
- `Algebra.Filtration.leadingSymbol`, `Algebra.Filtration.leadingSymbol_of_degree_eq_coe`.
- `Algebra.Filtration.initialIdeal`, `Algebra.Filtration.mem_initialIdeal_iff`,
  `Algebra.Filtration.symbol_mem_initialIdeal`, `Algebra.Filtration.initialIdeal_mono`.
- `Algebra.Filtration.degree_eq_bot_iff`, `Algebra.Filtration.leadingSymbol_eq_zero_iff`,
  `Algebra.Filtration.degree_le_coe_iff`, `Algebra.Filtration.degree_neg`,
  `Algebra.Filtration.degree_add_le`, `Algebra.Filtration.degree_mul_le`.

## References

* Vitor O. Ferreira, Érica Z. Fornaroli, Javier Sánchez, *Algebraic aspects of general free skew
  extensions of rings*, arXiv:2502.21058 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace Algebra.Filtration

/-! ### Filtration degree, leading symbols, and homogeneous initial left ideals -/

section Degree

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]

/-- `AssociatedGraded F` is nontrivial iff `A` is nontrivial, without assuming `F` is exhaustive. -/
theorem nontrivial_associatedGraded_iff (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] :
    Nontrivial (AssociatedGraded F) ↔ Nontrivial A := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial]
  refine not_congr ⟨fun h ↦ subsingleton_iff_zero_eq_one.mp ?_,
    fun h ↦ subsingleton_iff_zero_eq_one.mp ?_⟩
  · have h1 : symbol F 0 ⟨1, SetLike.one_mem_graded F⟩ = 0 := Subsingleton.elim _ _
    have hm : (1 : A) ∈ prev F 0 := (symbol_eq_zero_iff F ⟨1, SetLike.one_mem_graded F⟩).mp h1
    rw [prev_zero, Submodule.mem_bot] at hm
    exact hm.symm
  · rw [← symbol_one F]
    symm
    rw [symbol_eq_zero_iff, prev_zero, Submodule.mem_bot]
    exact Subsingleton.elim 1 0

/-- The associated graded algebra `AssociatedGraded F` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivialAssociatedGraded (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    [Nontrivial A] : Nontrivial (AssociatedGraded F) :=
  (nontrivial_associatedGraded_iff F).mpr inferInstance

/-- The `WithBot ℕ`-valued filtration degree `deg_F(a)`: `⊥` when `a = 0` or `a` lies in no step
`F n`, and `↑(sInf {n : ℕ | a ∈ F n})` otherwise. -/
noncomputable def degree (F : ℕ → Submodule R A) (a : A) : WithBot ℕ :=
  @ite _ (a ≠ 0 ∧ ∃ n : ℕ, a ∈ F n) (Classical.propDecidable _)
    ((sInf {n : ℕ | a ∈ F n} : ℕ) : WithBot ℕ) ⊥

/-- Definitional characterization of `degree F a`. -/
theorem degree_def (F : ℕ → Submodule R A) (a : A) :
    degree F a = @ite _ (a ≠ 0 ∧ ∃ n : ℕ, a ∈ F n) (Classical.propDecidable _)
      ((sInf {n : ℕ | a ∈ F n} : ℕ) : WithBot ℕ) ⊥ := by
  rfl

/-- The zero element has filtration degree `⊥`. -/
@[simp, grind =]
theorem degree_zero (F : ℕ → Submodule R A) : degree F 0 = ⊥ := by
  classical
  simp [degree_def]

/-- For a nonzero element `a : A` belonging to some step `F n`, `degree F a` equals the least
index `n` with `a ∈ F n`. -/
theorem degree_eq_coe_of_ne_zero (F : ℕ → Submodule R A) {a : A} (ha : a ≠ 0)
    (hex : ∃ n : ℕ, a ∈ F n) : degree F a = ((sInf {n : ℕ | a ∈ F n} : ℕ) : WithBot ℕ) := by
  classical
  simp [degree_def, ha, hex]

/-- Unconditional characterization of finite filtration degree: `degree F a = ↑n` iff
`a ∈ F n ∧ a ∉ prev F n`. -/
theorem degree_eq_coe_iff (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] {a : A} {n : ℕ} :
    degree F a = (n : WithBot ℕ) ↔ a ∈ F n ∧ a ∉ prev F n := by
  classical
  by_cases ha : a = 0
  · subst ha
    rw [degree_zero]
    refine ⟨fun h ↦ absurd h (by simp), fun ⟨_, hprev⟩ ↦ False.elim (hprev (prev F n).zero_mem)⟩
  · by_cases hex : ∃ k : ℕ, a ∈ F k
    · have hne : ({k : ℕ | a ∈ F k}).Nonempty := hex
      rw [degree_eq_coe_of_ne_zero F ha hex]
      change WithBot.some (sInf {k : ℕ | a ∈ F k}) = WithBot.some n ↔ _
      rw [WithBot.coe_inj]
      refine ⟨fun h ↦ ?_, fun ⟨han, hnot⟩ ↦ ?_⟩
      · subst h
        refine ⟨Nat.sInf_mem hne, ?_⟩
        cases h0 : sInf {k : ℕ | a ∈ F k} with
        | zero => simpa [prev_zero] using ha
        | succ m =>
          rw [prev_succ]
          exact Nat.notMem_of_lt_sInf (s := {k : ℕ | a ∈ F k}) (by omega)
      · refine le_antisymm (Nat.sInf_le (s := {k : ℕ | a ∈ F k}) han) ?_
        by_contra hlt
        push Not at hlt
        cases n with
        | zero => omega
        | succ m =>
          rw [prev_succ] at hnot
          exact hnot (mono F (Nat.lt_succ_iff.mp hlt) (Nat.sInf_mem hne))
    · have hbot : degree F a = ⊥ := by simp [degree_def, ha, hex]
      rw [hbot]
      exact ⟨fun h ↦ absurd h (by simp), fun ⟨han, _⟩ ↦ absurd ⟨n, han⟩ hex⟩

/-- Over a nontrivial algebra `A`, the multiplicative identity `1 : A` has filtration degree `0`. -/
@[simp]
theorem degree_one (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [Nontrivial A] :
    degree F 1 = 0 :=
  (degree_eq_coe_iff F (n := 0)).mpr
    ⟨SetLike.one_mem_graded F, by simp [prev_zero, one_ne_zero]⟩

/-- Leading homogeneous symbol `lt_F(a) ∈ AssociatedGraded F`: `symbol F n ⟨a, _⟩` when
`degree F a = ↑n`, and `0` when `degree F a = ⊥`. -/
noncomputable def leadingSymbol (F : ℕ → Submodule R A) (a : A) : AssociatedGraded F :=
  @dite _ (a ≠ 0 ∧ ∃ n : ℕ, a ∈ F n) (Classical.propDecidable _)
    (fun h ↦ symbol F (sInf {n : ℕ | a ∈ F n}) ⟨a, Nat.sInf_mem (s := {n : ℕ | a ∈ F n}) h.2⟩)
    (fun _ ↦ 0)

/-- Definitional characterization of `leadingSymbol F a`. -/
theorem leadingSymbol_def (F : ℕ → Submodule R A) (a : A) :
    leadingSymbol F a =
      @dite _ (a ≠ 0 ∧ ∃ n : ℕ, a ∈ F n) (Classical.propDecidable _)
        (fun h ↦ symbol F (sInf {n : ℕ | a ∈ F n})
          ⟨a, Nat.sInf_mem (s := {n : ℕ | a ∈ F n}) h.2⟩)
        (fun _ ↦ 0) := by
  rfl

/-- The leading symbol of `0 : A` is `0`. -/
@[simp, grind =]
theorem leadingSymbol_zero (F : ℕ → Submodule R A) : leadingSymbol F 0 = 0 := by
  classical
  simp [leadingSymbol_def]

/-- When `degree F a = ↑n`, `leadingSymbol F a = symbol F n ⟨a, ha⟩`. -/
theorem leadingSymbol_of_degree_eq_coe (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    {a : A} {n : ℕ} (hdeg : degree F a = (n : WithBot ℕ)) :
    leadingSymbol F a = symbol F n ⟨a, ((degree_eq_coe_iff F).mp hdeg).1⟩ := by
  obtain ⟨han, hprev⟩ := (degree_eq_coe_iff F).mp hdeg
  have ha : a ≠ 0 := by
    rintro rfl
    exact hprev (prev F n).zero_mem
  have hex : ∃ k : ℕ, a ∈ F k := ⟨n, han⟩
  have hsInf : sInf {k : ℕ | a ∈ F k} = n :=
    Option.some.inj ((degree_eq_coe_of_ne_zero F ha hex).symm.trans hdeg)
  have hcond : a ≠ 0 ∧ ∃ k : ℕ, a ∈ F k := ⟨ha, hex⟩
  rw [leadingSymbol_def, dite_eq_left_of_eq_true (eq_true hcond)]
  subst hsInf
  rfl

private lemma of_mul_apply_add (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    (i j : ℕ) (x : GradedPiece F i) (u : AssociatedGraded F) :
    (DirectSum.of (GradedPiece F) i x * u) (i + j) = gradedMul F i j x (u j) := by
  induction u using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add p q hp hq =>
    rw [mul_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hp, hq]
  | of k y =>
    rw [DirectSum.of_mul_of]
    by_cases hjk : k = j
    · subst hjk
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      rfl
    · have hik : i + j ≠ i + k := fun h ↦ hjk (Nat.add_left_cancel h.symm)
      rw [DirectSum.of_eq_of_ne _ _ _ hik, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjk), map_zero]

private lemma of_mul_apply_lt (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    {i n : ℕ} (hin : n < i) (x : GradedPiece F i) (u : AssociatedGraded F) :
    (DirectSum.of (GradedPiece F) i x * u) n = 0 := by
  induction u using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply]
  | add p q hp hq => rw [mul_add, DirectSum.add_apply, hp, hq, add_zero]
  | of k y =>
    rw [DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)

/-- Homogeneous initial left ideal `in_F(I) ≤ AssociatedGraded F` of a left ideal `I : Ideal A`. -/
def initialIdeal (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] (I : Ideal A) :
    Ideal (AssociatedGraded F) where
  carrier := {u : AssociatedGraded F |
    ∀ n : ℕ, ∃ a : F n, (a : A) ∈ I ∧ u n = principalSymbol F n a}
  zero_mem' n := ⟨0, I.zero_mem, by rw [DirectSum.zero_apply, map_zero]⟩
  add_mem' {u v} hu hv n := by
    obtain ⟨a, haI, hau⟩ := hu n
    obtain ⟨b, hbI, hbv⟩ := hv n
    refine ⟨a + b, I.add_mem haI hbI, ?_⟩
    rw [DirectSum.add_apply, hau, hbv, ← map_add]
  smul_mem' g {u} hu := by
    change ∀ n : ℕ, ∃ a : F n, (a : A) ∈ I ∧ (g * u) n = principalSymbol F n a
    induction g using DirectSum.induction_on with
    | zero =>
      intro n
      exact ⟨0, I.zero_mem, by rw [zero_mul, DirectSum.zero_apply, map_zero]⟩
    | add p q hp hq =>
      intro n
      obtain ⟨a, haI, hap⟩ := hp n
      obtain ⟨b, hbI, hbq⟩ := hq n
      refine ⟨a + b, I.add_mem haI hbI, ?_⟩
      rw [add_mul, DirectSum.add_apply, hap, hbq, ← map_add]
    | of i x =>
      obtain ⟨c, rfl⟩ := principalSymbol_surjective F i x
      intro n
      rcases lt_or_ge n i with hlt | hge
      · exact ⟨0, I.zero_mem, by rw [of_mul_apply_lt F hlt, map_zero]⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
        obtain ⟨b, hbI, hbu⟩ := hu j
        refine ⟨⟨c.val * b.val, SetLike.mul_mem_graded c.property b.property⟩, I.mul_mem_left
            c.val hbI, ?_⟩
        rw [of_mul_apply_add F i j, hbu, gradedMul_principalSymbol]

/-- Membership characterization of the homogeneous initial left ideal `initialIdeal F I`: each
homogeneous component `u n` lifts to the principal symbol of an element of `F n ∩ I`. -/
@[grind =]
theorem mem_initialIdeal_iff (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] (I : Ideal A)
    (u : AssociatedGraded F) :
    u ∈ initialIdeal F I ↔
      ∀ n : ℕ, ∃ a : F n, (a : A) ∈ I ∧ u n = principalSymbol F n a := Iff.rfl

/-- If `a ∈ F n` and `a ∈ I`, then `symbol F n ⟨a, ha⟩ ∈ initialIdeal F I`. -/
theorem symbol_mem_initialIdeal (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    {I : Ideal A} {n : ℕ} {a : A} (haF : a ∈ F n) (haI : a ∈ I) :
    symbol F n ⟨a, haF⟩ ∈ initialIdeal F I := by
  rw [mem_initialIdeal_iff]
  intro k
  by_cases hnk : n = k
  · subst hnk
    refine ⟨⟨a, haF⟩, haI, ?_⟩
    rw [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · refine ⟨0, I.zero_mem, ?_⟩
    rw [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnk), map_zero]

/-- `initialIdeal F` is monotone with respect to inclusion of left ideals. -/
theorem initialIdeal_mono (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] {I J : Ideal A}
    (hIJ : I ≤ J) : initialIdeal F I ≤ initialIdeal F J := fun _ hu n ↦ by
  obtain ⟨a, haI, hau⟩ := hu n
  exact ⟨a, hIJ haI, hau⟩

/-! ### Exhaustive degree calculus -/

section ExhaustiveDegree

variable (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsExhaustive F]

/-- For an exhaustive filtration `F`, `degree F a = ⊥` iff `a = 0`. -/
@[simp, grind =]
theorem degree_eq_bot_iff {a : A} : degree F a = ⊥ ↔ a = 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  · rw [degree_eq_coe_of_ne_zero F ha (exists_mem F a)]
    simp [ha]

/-- For an exhaustive filtration `F`, `leadingSymbol F a = 0` iff `a = 0`. -/
@[simp, grind =]
theorem leadingSymbol_eq_zero_iff {a : A} : leadingSymbol F a = 0 ↔ a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hex := exists_mem F a
    have hdeg := degree_eq_coe_of_ne_zero F ha hex
    rw [leadingSymbol_of_degree_eq_coe F hdeg, symbol_eq_zero_iff]
    exact ⟨fun hp ↦ absurd hp ((degree_eq_coe_iff F).mp hdeg).2, fun h ↦ absurd h ha⟩

/-- For an exhaustive filtration, `degree F a ≤ ↑n ↔ a ∈ F n`. -/
@[simp, grind =]
theorem degree_le_coe_iff {a : A} {n : ℕ} : degree F a ≤ (n : WithBot ℕ) ↔ a ∈ F n := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hex := exists_mem F a
    rw [degree_eq_coe_of_ne_zero F ha hex]
    change WithBot.some (sInf {k : ℕ | a ∈ F k}) ≤ WithBot.some n ↔ _
    rw [WithBot.coe_le_coe]
    exact ⟨fun h ↦ mono F h (Nat.sInf_mem (s := {k : ℕ | a ∈ F k}) hex),
      fun h ↦ Nat.sInf_le (s := {k : ℕ | a ∈ F k}) h⟩

/-- Filtration degree is invariant under negation: `degree F (-a) = degree F a`. -/
@[simp]
theorem degree_neg (a : A) : degree F (-a) = degree F a := by
  by_cases ha : a = 0
  · simp [ha]
  · obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp ha)
    have hna : degree F (-a) = (n : WithBot ℕ) := by
      obtain ⟨han, hprev⟩ := (degree_eq_coe_iff F).mp hn.symm
      exact (degree_eq_coe_iff F).mpr
        ⟨(F n).neg_mem han, fun hp ↦ hprev (by simpa using (prev F n).neg_mem hp)⟩
    exact hna.trans hn

/-- Ultrametric inequality `degree F (a + b) ≤ max (degree F a) (degree F b)`. -/
theorem degree_add_le (a b : A) : degree F (a + b) ≤ max (degree F a) (degree F b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp ha)
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp hb)
  rw [← hm, ← hn]
  change degree F (a + b) ≤ ((max m n : ℕ) : WithBot ℕ)
  rw [degree_le_coe_iff]
  exact (F (max m n)).add_mem
    (mono F (le_max_left m n) ((degree_le_coe_iff F).mp (le_of_eq hm.symm)))
    (mono F (le_max_right m n) ((degree_le_coe_iff F).mp (le_of_eq hn.symm)))

/-- Subadditivity `degree F (a * b) ≤ degree F a + degree F b` under multiplication. -/
theorem degree_mul_le (a b : A) : degree F (a * b) ≤ degree F a + degree F b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp ha)
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp hb)
  rw [← hm, ← hn]
  change degree F (a * b) ≤ ((m + n : ℕ) : WithBot ℕ)
  rw [degree_le_coe_iff]
  exact SetLike.mul_mem_graded
    ((degree_le_coe_iff F).mp (le_of_eq hm.symm))
    ((degree_le_coe_iff F).mp (le_of_eq hn.symm))

end ExhaustiveDegree

end Degree

end Algebra.Filtration
