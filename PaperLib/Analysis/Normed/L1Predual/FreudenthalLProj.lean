module

public import PaperLib.Analysis.Normed.L1Predual.MProjections
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian

/-!
# Freudenthal Spectral Approximation and Predual $L$-Projections

Using the Boolean algebra of components and $M$-projections from `MProjections`, this file proves
the Freudenthal spectral approximation theorem for `DualAMSpace E` and establishes weak*-continuity
of $M$-projections via the Krein–Šmulian separation theorem, yielding exact predual $L$-projections
`A.lProj : E →L[ℝ] E` satisfying `‖f‖ = ‖A.lProj p f‖ + ‖f - A.lProj p f‖`.

## References

- J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964).
- P. Harmand, D. Werner, and W. Werner, *M-Ideals in Banach Spaces and Banach Algebras*,
  Lecture Notes in Mathematics **1547**, Springer, 1993.
- H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Grundlehren **208**,
  Springer, 1974.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology
open Set Metric Filter

namespace PaperLib.Analysis.Normed.L1Predual

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Freudenthal

variable (A : DualAMSpace E)

private lemma compOfNonneg_exists {v : StrongDual ℝ E} (_hv : A.le 0 v) :
    ∃ q : StrongDual ℝ E,
      (∀ n : ℕ, A.le (A.inf A.unit ((n : ℝ) • v)) q) ∧
      ∀ w, (∀ n : ℕ, A.le (A.inf A.unit ((n : ℝ) • v)) w) → A.le q w := by
  let S : Set (StrongDual ℝ E) := { w | ∃ n : ℕ, w = A.inf A.unit ((n : ℝ) • v) }
  have h0 : A.inf A.unit ((0 : ℕ) • v) ∈ S := ⟨0, by simp⟩
  have hub : ∀ w ∈ S, A.le w A.unit := by rintro _ ⟨n, rfl⟩; exact A.inf_le_left _ _
  obtain ⟨q, hq1, hq2⟩ := A.exists_sSup h0 hub
  refine ⟨q, fun n ↦ hq1 _ ⟨n, rfl⟩, fun w hw ↦ hq2 w ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hw n

private noncomputable def compOfNonneg {v : StrongDual ℝ E} (hv : A.le 0 v) : A.Comp :=
  let q := Classical.choose (compOfNonneg_exists A hv)
  have hq_ge : ∀ n : ℕ, A.le (A.inf A.unit ((n : ℝ) • v)) q :=
    (Classical.choose_spec (compOfNonneg_exists A hv)).1
  have hq_lub : ∀ w, (∀ n : ℕ, A.le (A.inf A.unit ((n : ℝ) • v)) w) → A.le q w :=
    (Classical.choose_spec (compOfNonneg_exists A hv)).2
  have hq0 : A.le 0 q := by
    simpa only [Nat.cast_zero, zero_smul, A.inf_eq_right A.zero_le_unit] using hq_ge 0
  have hqe : A.le q A.unit := hq_lub A.unit fun n ↦ A.inf_le_left _ _
  have hdisj : A.inf q (A.unit - q) = 0 := by
    set w := A.inf q (A.unit - q)
    have hw0 : A.le 0 w := A.le_inf hq0 (A.le_iff_sub_nonneg.mp hqe)
    have hstep : ∀ n : ℕ, A.le (A.inf A.unit ((n : ℝ) • v)) (q - (2 : ℝ)⁻¹ • w) := by
      intro n
      set a := A.inf A.unit ((n : ℝ) • v)
      have ha_le : A.le a q := hq_ge n
      have hqa0 : A.le 0 (q - a) := A.le_iff_sub_nonneg.mp ha_le
      have ha0 : A.le 0 a :=
        A.le_inf A.zero_le_unit (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg n) hv)
      have hw1 : A.le w ((q - a) + A.inf a (A.unit - q)) := by
        have hsplit : q = (q - a) + a := by module
        have hle := A.inf_add_le hqa0 ha0 (A.le_iff_sub_nonneg.mp hqe)
        rw [← hsplit] at hle
        exact A.le_trans hle (A.le_add_right (A.inf_le_left _ _) _)
      have hdoub : A.le (a + A.inf (A.unit - a) ((n : ℝ) • v)) q := by
        have heq : a + A.inf (A.unit - a) ((n : ℝ) • v) =
            A.inf A.unit (a + (n : ℝ) • v) := by
          rw [← A.add_inf, add_sub_cancel]
        rw [heq]
        have hle2 : A.le (a + (n : ℝ) • v) (((2 * n : ℕ) : ℝ) • v) := by
          have h2n : ((2 * n : ℕ) : ℝ) • v = (n : ℝ) • v + (n : ℝ) • v := by
            rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, add_smul]
          rw [h2n]
          exact A.le_add_right (A.inf_le_right _ _) _
        exact A.le_trans (A.inf_mono (A.le_refl A.unit) hle2) (hq_ge (2 * n))
      have hw2 : A.le (A.inf a (A.unit - q)) (q - a) := by
        have hsub : A.le (A.unit - q) (A.unit - a) := A.le_add_left (A.le_neg ha_le) A.unit
        have h1 : A.le (A.inf a (A.unit - q)) (A.inf (A.unit - a) ((n : ℝ) • v)) := by
          rw [A.inf_comm (A.unit - a)]
          exact A.inf_mono (A.inf_le_right _ _) hsub
        exact A.le_trans h1 (A.le_sub_iff.mpr (by simpa only [add_comm] using hdoub))
      have hw3 : A.le w ((2 : ℝ) • (q - a)) := by
        have h2 : (2 : ℝ) • (q - a) = (q - a) + (q - a) := by module
        rw [h2]
        exact A.le_trans hw1 (A.le_add_left hw2 (q - a))
      have hw4 := A.le_smul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) hw3
      have h2inv : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
      rw [smul_smul, h2inv, one_smul] at hw4
      have h5 := A.le_add_left (A.le_neg hw4) q
      have h6 : q + -(q - a) = a := by module
      have h7 : q + -((2 : ℝ)⁻¹ • w) = q - (2 : ℝ)⁻¹ • w := by module
      rwa [h6, h7] at h5
    have hq_le := hq_lub (q - (2 : ℝ)⁻¹ • w) hstep
    have hneg := A.le_add_left hq_le (-q)
    have h1 : -q + q = 0 := by module
    have h2 : -q + (q - (2 : ℝ)⁻¹ • w) = -((2 : ℝ)⁻¹ • w) := by module
    rw [h1, h2] at hneg
    have h3 : A.le ((2 : ℝ)⁻¹ • w) 0 := by simpa only [neg_neg, neg_zero] using A.le_neg hneg
    have h4 := A.le_smul (by positivity : (0 : ℝ) ≤ 2) h3
    rw [smul_smul, smul_zero] at h4
    norm_num at h4
    exact A.le_antisymm h4 hw0
  ⟨q, hq0, hqe, hdisj⟩

private lemma compOfNonneg_disjoint_compl {v : StrongDual ℝ E} (hv : A.le 0 v) :
    A.inf v (A.unit - (compOfNonneg A hv).val) = 0 := by
  set q := (compOfNonneg A hv).val
  have hq_ge : ∀ n : ℕ, A.le (A.inf A.unit ((n : ℝ) • v)) q :=
    (Classical.choose_spec (compOfNonneg_exists A hv)).1
  have hq_lub : ∀ w, (∀ n : ℕ, A.le (A.inf A.unit ((n : ℝ) • v)) w) → A.le q w :=
    (Classical.choose_spec (compOfNonneg_exists A hv)).2
  set w := A.inf v (A.unit - q)
  have hw0 : A.le 0 w := A.le_inf hv (A.compCompl (compOfNonneg A hv)).property.1
  have hstep : ∀ n : ℕ, A.le (A.inf A.unit ((n : ℝ) • v)) (q - w) := by
    intro n
    set m := n + 1
    set a := A.inf A.unit ((m : ℝ) • v)
    have hnm : A.le (A.inf A.unit ((n : ℝ) • v)) a := by
      refine A.inf_mono (A.le_refl A.unit) ?_
      rw [A.le_iff_sub_nonneg, ← sub_smul]
      have hle : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ n
      simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr hle) hv
    have ha_le : A.le a q := hq_ge m
    have hdoub : A.le (a + A.inf (A.unit - a) ((m : ℝ) • v)) q := by
      have heq : a + A.inf (A.unit - a) ((m : ℝ) • v) = A.inf A.unit (a + (m : ℝ) • v) := by
        rw [← A.add_inf, add_sub_cancel]
      rw [heq]
      have hle2 : A.le (a + (m : ℝ) • v) (((2 * m : ℕ) : ℝ) • v) := by
        have h2m : ((2 * m : ℕ) : ℝ) • v = (m : ℝ) • v + (m : ℝ) • v := by
          rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, add_smul]
        rw [h2m]
        exact A.le_add_right (A.inf_le_right _ _) _
      exact A.le_trans (A.inf_mono (A.le_refl A.unit) hle2) (hq_ge (2 * m))
    have hvm : A.le v ((m : ℝ) • v) := by
      rw [A.le_iff_sub_nonneg]
      have heq : (m : ℝ) • v - v = ((n : ℝ)) • v := by
        dsimp only [m]; rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; module
      rw [heq]
      simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg n) hv
    have hw_le : A.le w (A.inf (A.unit - a) ((m : ℝ) • v)) := by
      rw [A.inf_comm (A.unit - a)]
      exact A.inf_mono hvm (A.le_add_left (A.le_neg ha_le) A.unit)
    have hwa : A.le (a + w) q := A.le_trans (A.le_add_left hw_le a) hdoub
    exact A.le_trans hnm (A.le_sub_iff.mpr hwa)
  have hq_le := hq_lub (q - w) hstep
  have hneg := A.le_add_left hq_le (-q)
  have h1 : -q + q = 0 := by module
  have h2 : -q + (q - w) = -w := by module
  rw [h1, h2] at hneg
  exact A.le_antisymm (by simpa only [neg_neg, neg_zero] using A.le_neg hneg) hw0

private lemma compOfNonneg_disjoint_of_inf_zero {u v : StrongDual ℝ E}
    (hu : A.le 0 u) (hv : A.le 0 v) (hdisj : A.inf u v = 0) :
    A.inf u (compOfNonneg A hv).val = 0 := by
  set q := (compOfNonneg A hv).val
  have hq_lub : ∀ w, (∀ n : ℕ, A.le (A.inf A.unit ((n : ℝ) • v)) w) → A.le q w :=
    (Classical.choose_spec (compOfNonneg_exists A hv)).2
  set w := A.inf u q
  have hw0 : A.le 0 w := A.le_inf hu (compOfNonneg A hv).property.1
  have hstep : ∀ n : ℕ, A.le (A.inf A.unit ((n : ℝ) • v)) (q - w) := by
    intro n
    have hdisj_n : A.inf (A.inf A.unit ((n : ℝ) • v)) w = 0 := by
      refine A.le_antisymm ?_
        (A.le_inf (A.le_inf A.zero_le_unit
          (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg n) hv)) hw0)
      have h1 := A.inf_mono (A.inf_le_right A.unit ((n : ℝ) • v)) (A.inf_le_left u q)
      rw [A.inf_comm ((n : ℝ) • v) u, A.inf_nsmul_eq_zero hu hv hdisj n] at h1
      exact h1
    have hsup := A.sup_add_inf (A.inf A.unit ((n : ℝ) • v)) w
    rw [hdisj_n, add_zero] at hsup
    refine A.le_sub_iff.mpr ?_
    rw [← hsup]
    exact A.sup_le ((Classical.choose_spec (compOfNonneg_exists A hv)).1 n) (A.inf_le_right u q)
  have hq_le := hq_lub (q - w) hstep
  have hneg := A.le_add_left hq_le (-q)
  have h1 : -q + q = 0 := by module
  have h2 : -q + (q - w) = -w := by module
  rw [h1, h2] at hneg
  exact A.le_antisymm (by simpa only [neg_neg, neg_zero] using A.le_neg hneg) hw0

private lemma compOfNonneg_mono {v₁ v₂ : StrongDual ℝ E}
    (hv₁ : A.le 0 v₁) (hv₂ : A.le 0 v₂) (h12 : A.le v₁ v₂) :
    A.le (compOfNonneg A hv₁).val (compOfNonneg A hv₂).val :=
  (Classical.choose_spec (compOfNonneg_exists A hv₁)).2 _ fun n ↦
    A.le_trans (A.inf_mono (A.le_refl A.unit) (A.le_smul (Nat.cast_nonneg n) h12))
      ((Classical.choose_spec (compOfNonneg_exists A hv₂)).1 n)

private lemma mProj_spectral_ge (u : StrongDual ℝ E) (t : ℝ) :
    let p := compOfNonneg A (A.posPart_nonneg (u - t • A.unit))
    A.le (t • p.val) (A.mProj p u) := by
  intro p
  set w := u - t • A.unit
  have hneg0 : A.mProj p (A.negPart w) = 0 :=
    A.mProj_eq_zero_of_inf_zero p (A.negPart_nonneg w)
      (compOfNonneg_disjoint_of_inf_zero A (A.negPart_nonneg w) (A.posPart_nonneg w)
        (by rw [A.inf_comm]; exact A.posPart_inf_negPart w))
  have hpos : A.le 0 (A.mProj p w) := by
    rw [← A.posPart_sub_negPart w, map_sub, hneg0, sub_zero]
    exact A.mProj_nonneg p (A.posPart_nonneg w)
  have heq : A.mProj p w = A.mProj p u - t • p.val := by
    dsimp only [w]
    rw [map_sub, map_smul, A.mProj_unit]
  rw [heq] at hpos
  exact A.le_iff_sub_nonneg.mpr hpos

private lemma mProj_spectral_le (u : StrongDual ℝ E) (t : ℝ) :
    let p := compOfNonneg A (A.posPart_nonneg (u - t • A.unit))
    A.le (A.mProj (A.compCompl p) u) (t • (A.compCompl p).val) := by
  intro p
  set w := u - t • A.unit
  have hpos0 : A.mProj (A.compCompl p) (A.posPart w) = 0 :=
    A.mProj_eq_zero_of_inf_zero (A.compCompl p) (A.posPart_nonneg w)
      (compOfNonneg_disjoint_compl A (A.posPart_nonneg w))
  have hle0 : A.le (A.mProj (A.compCompl p) w) 0 := by
    rw [← A.posPart_sub_negPart w, map_sub, hpos0, zero_sub]
    simpa only [neg_zero] using A.le_neg (A.mProj_nonneg (A.compCompl p) (A.negPart_nonneg w))
  have heq : A.mProj (A.compCompl p) w =
      A.mProj (A.compCompl p) u - t • (A.compCompl p).val := by
    dsimp only [w]
    rw [map_sub, map_smul, A.mProj_unit]
  rw [heq] at hle0
  exact A.sub_le_iff.mp hle0 |> fun h ↦ by simpa only [zero_add] using h

/-- For every `u : StrongDual ℝ E`, there exists a component `p : A.Comp` separating the positive
and negative parts of `u`: `0 ≤ A.mProj p u` and `A.mProj (A.compCompl p) u ≤ 0`. -/
theorem DualAMSpace.exists_comp_mProj_nonneg_nonpos (u : StrongDual ℝ E) :
    ∃ p : A.Comp, A.le 0 (A.mProj p u) ∧ A.le (A.mProj (A.compCompl p) u) 0 := by
  refine ⟨compOfNonneg A (A.posPart_nonneg (u - (0 : ℝ) • A.unit)), ?_, ?_⟩
  · simpa only [zero_smul] using mProj_spectral_ge A u 0
  · simpa only [zero_smul] using mProj_spectral_le A u 0

/-- **Freudenthal spectral approximation theorem** for `DualAMSpace E`: every element of
`StrongDual ℝ E` is norm-approximated arbitrarily closely by finite linear combinations of
pairwise disjoint components of `A.unit`. -/
theorem DualAMSpace.freudenthal (u : StrongDual ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (d : Fin n → A.Comp),
      (∀ i j, i ≠ j → A.inf (d i).val (d j).val = 0) ∧
      (∑ i, (d i).val = A.unit) ∧
      ‖u - ∑ i, c i • (d i).val‖ ≤ ε := by
  let M : ℝ := ‖u‖ + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (by linarith : (0 : ℝ) < 2 * M) hε]
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  let step : ℝ := 2 * M / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (by linarith) hNposR
  have hstep_le : step ≤ ε := by
    dsimp only [step]
    rw [div_le_iff₀ hNposR]
    have h1 := (div_lt_iff₀ hε).mp hN
    linarith
  let t (k : ℕ) : ℝ := -M + (k : ℝ) * step
  let p (k : ℕ) : A.Comp := compOfNonneg A (A.posPart_nonneg (u - t k • A.unit))
  have hp_anti : ∀ k : ℕ, A.le (p (k + 1)).val (p k).val := fun k ↦ by
    refine compOfNonneg_mono A _ _ (A.sup_mono ?_ (A.le_refl 0))
    have ht_le : t k ≤ t (k + 1) := by
      dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]; nlinarith
    rw [A.le_iff_sub_nonneg]
    have heq : (u - t k • A.unit) - (u - t (k + 1) • A.unit) = (t (k + 1) - t k) • A.unit := by
      module
    rw [heq]
    simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr ht_le) A.zero_le_unit
  have hp0 : (p 0).val = A.unit := by
    refine A.le_antisymm (p 0).property.2.1 ?_
    have h1 : A.le A.unit (u - t 0 • A.unit) := by
      have ht0 : t 0 = -M := by simp [t]
      rw [ht0, neg_smul, sub_neg_eq_add]
      have hu_lo : A.le ((-‖u‖) • A.unit) u :=
        ((A.norm_le_iff u (norm_nonneg u)).mp le_rfl).1
      have h2 := A.le_add_right hu_lo (M • A.unit)
      have heq : (-‖u‖) • A.unit + M • A.unit = A.unit := by
        dsimp only [M]; module
      rwa [heq] at h2
    have h2 : A.le A.unit (A.posPart (u - t 0 • A.unit)) :=
      A.le_trans h1 (A.le_sup_left _ _)
    have h3 := (Classical.choose_spec (compOfNonneg_exists A
      (A.posPart_nonneg (u - t 0 • A.unit)))).1 1
    rw [Nat.cast_one, one_smul, A.inf_eq_left h2] at h3
    exact h3
  have hpN : (p N).val = 0 := by
    have htN : t N = M := by
      dsimp only [t, step]
      rw [mul_div_cancel₀ _ hNposR.ne']; ring
    have hpos0 : A.posPart (u - t N • A.unit) = 0 := by
      rw [htN]
      have hu_hi : A.le u (M • A.unit) :=
        ((A.norm_le_iff u hMpos.le).mp (by dsimp only [M]; linarith)).2
      exact A.sup_eq_right (A.sub_le_iff.mpr (by simpa only [zero_add] using hu_hi))
    refine A.le_antisymm ?_ (p N).property.1
    refine (Classical.choose_spec (compOfNonneg_exists A
      (A.posPart_nonneg (u - t N • A.unit)))).2 0 fun n ↦ ?_
    rw [hpos0, smul_zero, A.inf_eq_right A.zero_le_unit]
    exact A.le_refl 0
  let d (i : Fin N) : A.Comp :=
    ⟨(p i.val).val - (p (i.val + 1)).val,
      A.isComp_sub (p i.val).property (p (i.val + 1)).property (hp_anti i.val)⟩
  have hsum_d : ∑ i : Fin N, (d i).val = A.unit := by
    have hteles : ∀ m : ℕ,
        ∑ i ∈ Finset.range m, ((p i).val - (p (i + 1)).val) = (p 0).val - (p m).val := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        module
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (p i).val - (p (i + 1)).val) N, hteles N, hp0, hpN,
      sub_zero]
  have hd_disj : ∀ i j : Fin N, i ≠ j → A.inf (d i).val (d j).val = 0 := by
    have hp_anti_le : ∀ {a b : ℕ}, a ≤ b → A.le (p b).val (p a).val := by
      intro a b hab
      induction hab with
      | refl => exact A.le_refl _
      | @step m _ ih => exact A.le_trans (hp_anti m) ih
    have haux : ∀ i j : Fin N, i.val < j.val → A.inf (d i).val (d j).val = 0 := by
      intro i j hij
      refine A.le_antisymm ?_ (A.le_inf (d i).property.1 (d j).property.1)
      have hdi : A.le (d i).val (A.unit - (p (i.val + 1)).val) :=
        A.le_add_right (p i.val).property.2.1 (-(p (i.val + 1)).val)
      have hdj : A.le (d j).val (p (i.val + 1)).val := by
        have h1 : A.le (d j).val (p j.val).val := by
          dsimp only [d]
          exact A.sub_le_iff.mpr
            (by simpa only [add_zero] using A.le_add_left (p (j.val + 1)).property.1 _)
        exact A.le_trans h1 (hp_anti_le hij)
      exact A.le_trans (A.inf_mono hdi hdj)
        (by rw [A.inf_comm, (p (i.val + 1)).property.2.2]; exact A.le_refl 0)
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact haux i j hlt
    · rw [A.inf_comm]; exact haux j i hgt
  have hsum_mProj : ∑ i : Fin N, A.mProj (d i) u = u := by
    have hsum_gen : ∀ m : ℕ,
        ∑ i ∈ Finset.range m, A.mProj ⟨(p i).val - (p (i + 1)).val,
          A.isComp_sub (p i).property (p (i + 1)).property (hp_anti i)⟩ u =
        A.mProj (p 0) u - A.mProj (p m) u := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        set dm : A.Comp := ⟨(p m).val - (p (m + 1)).val,
          A.isComp_sub (p m).property (p (m + 1)).property (hp_anti m)⟩
        have hdisj : A.inf dm.val (p (m + 1)).val = 0 := by
          refine A.le_antisymm ?_ (A.le_inf dm.property.1 (p (m + 1)).property.1)
          have h1 : A.le dm.val (A.unit - (p (m + 1)).val) :=
            A.le_add_right (p m).property.2.1 (-(p (m + 1)).val)
          exact A.le_trans (A.inf_mono h1 (A.le_refl _))
            (by rw [A.inf_comm, (p (m + 1)).property.2.2]; exact A.le_refl 0)
        have hsup : A.compSup dm (p (m + 1)) = p m := by
          apply Subtype.ext
          change A.sup dm.val (p (m + 1)).val = (p m).val
          have h := A.sup_add_inf dm.val (p (m + 1)).val
          rw [hdisj, add_zero] at h
          rw [h]; dsimp only [dm]; module
        have hadd := A.mProj_add_of_disjoint hdisj u
        rw [hsup] at hadd
        calc (A.mProj (p 0) u - A.mProj (p m) u) + A.mProj dm u
          _ = (A.mProj (p 0) u - (A.mProj dm u + A.mProj (p (m + 1)) u)) + A.mProj dm u := by
            rw [hadd]
          _ = A.mProj (p 0) u - A.mProj (p (m + 1)) u := by module
    have hfin := hsum_gen N
    have h0eq : p 0 = A.compUnit := Subtype.ext hp0
    have hNeq : p N = A.compZero := Subtype.ext hpN
    rw [h0eq, hNeq, A.mProj_unit_comp, A.mProj_zero, sub_zero] at hfin
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ A.mProj ⟨(p i).val - (p (i + 1)).val,
      A.isComp_sub (p i).property (p (i + 1)).property (hp_anti i)⟩ u) N).trans hfin
  have hbound_each : ∀ i : Fin N,
      A.le 0 (A.mProj (d i) u - t i.val • (d i).val) ∧
      A.le (A.mProj (d i) u - t i.val • (d i).val) (step • (d i).val) := by
    intro i
    have hdi_le_pi : A.compInf (d i) (p i.val) = d i := by
      apply Subtype.ext
      change A.inf (d i).val (p i.val).val = (d i).val
      refine A.inf_eq_left ?_
      dsimp only [d]
      exact A.sub_le_iff.mpr
        (by simpa only [add_zero] using A.le_add_left (p (i.val + 1)).property.1 _)
    have hdi_le_compl : A.compInf (d i) (A.compCompl (p (i.val + 1))) = d i := by
      apply Subtype.ext
      change A.inf (d i).val (A.unit - (p (i.val + 1)).val) = (d i).val
      exact A.inf_eq_left (A.le_add_right (p i.val).property.2.1 (-(p (i.val + 1)).val))
    have hlo : A.le (t i.val • (d i).val) (A.mProj (d i) u) := by
      have h1 := A.mProj_mono (d i) (mProj_spectral_ge A u (t i.val))
      rw [map_smul, A.mProj_apply_comp, A.mProj_comp] at h1
      change A.le (t i.val • (A.compInf (d i) (p i.val)).val)
        (A.mProj (A.compInf (d i) (p i.val)) u) at h1
      rwa [hdi_le_pi] at h1
    have hhi : A.le (A.mProj (d i) u) (t (i.val + 1) • (d i).val) := by
      have h1 := A.mProj_mono (d i) (mProj_spectral_le A u (t (i.val + 1)))
      rw [map_smul, A.mProj_apply_comp, A.mProj_comp] at h1
      change A.le (A.mProj (A.compInf (d i) (A.compCompl (p (i.val + 1)))) u)
        (t (i.val + 1) • (A.compInf (d i) (A.compCompl (p (i.val + 1)))).val) at h1
      rwa [hdi_le_compl] at h1
    refine ⟨A.le_iff_sub_nonneg.mp hlo, ?_⟩
    have hstep_eq : t (i.val + 1) - t i.val = step := by
      dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]; ring
    have hsub := A.le_add_right hhi (-(t i.val • (d i).val))
    have heq : t (i.val + 1) • (d i).val + -(t i.val • (d i).val) = step • (d i).val := by
      rw [← sub_eq_add_neg, ← sub_smul, hstep_eq]
    rwa [← sub_eq_add_neg, heq] at hsub
  refine ⟨N, fun i ↦ t i.val, d, hd_disj, hsum_d, ?_⟩
  have hdiff : u - ∑ i : Fin N, t i.val • (d i).val =
      ∑ i : Fin N, (A.mProj (d i) u - t i.val • (d i).val) := by
    rw [Finset.sum_sub_distrib, hsum_mProj]
  have hsum_nonneg : ∀ (s : Finset (Fin N)) (f : Fin N → StrongDual ℝ E),
      (∀ i ∈ s, A.le 0 (f i)) → A.le 0 (∑ i ∈ s, f i) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      simpa only [add_zero] using
        A.le_add (hf a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hsum_le : ∀ (s : Finset (Fin N)) (f g : Fin N → StrongDual ℝ E),
      (∀ i ∈ s, A.le (f i) (g i)) → A.le (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    intro s f g hfg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      exact A.le_add (hfg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
  have hge0 : A.le 0 (u - ∑ i : Fin N, t i.val • (d i).val) := by
    rw [hdiff]
    exact hsum_nonneg Finset.univ _ fun i _ ↦ (hbound_each i).1
  have hle_eps : A.le (u - ∑ i : Fin N, t i.val • (d i).val) (ε • A.unit) := by
    rw [hdiff]
    have h1 := hsum_le Finset.univ _ (fun i ↦ step • (d i).val) fun i _ ↦ (hbound_each i).2
    rw [← Finset.smul_sum, hsum_d] at h1
    have h2 : A.le (step • A.unit) (ε • A.unit) := by
      rw [A.le_iff_sub_nonneg, ← sub_smul]
      simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr hstep_le) A.zero_le_unit
    exact A.le_trans h1 h2
  exact (A.norm_le_iff_of_nonneg hge0 hε.le).mpr hle_eps

end Freudenthal

section PredualLProjections

open WeakDual

variable (A : DualAMSpace E)

private lemma mProj_range_inter_closedBall_isClosed (p : A.Comp) (R : ℝ) :
    IsClosed ({ w : WeakDual ℝ E | A.mProj p (toStrongDual w) = toStrongDual w } ∩
      toStrongDual ⁻¹' closedBall 0 R) := by
  refine isClosed_of_closure_subset fun u hu ↦ ?_
  have huR : u ∈ toStrongDual ⁻¹' closedBall 0 R :=
    (WeakDual.isClosed_closedBall 0 R).closure_subset (closure_mono inter_subset_right hu)
  refine ⟨?_, huR⟩
  change A.mProj p (toStrongDual u) = toStrongDual u
  by_contra hne
  set uS : StrongDual ℝ E := toStrongDual u
  set v : StrongDual ℝ E := uS - A.mProj p uS
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hR_nn : 0 ≤ R := by
    have := mem_closedBall_zero_iff.mp huR
    exact (norm_nonneg uS).trans this
  set M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hRM : R ≤ M := le_max_left R 1
  let c : ℝ := 2 * M / ‖v‖
  have hc_pos : 0 < c := div_pos (by linarith) hv_pos
  let shift : WeakDual ℝ E := StrongDual.toWeakDual (-A.mProj p uS + c • v)
  have hcont : Continuous (fun w : WeakDual ℝ E ↦ w + shift) :=
    continuous_id.add continuous_const
  have hsub : (fun w : WeakDual ℝ E ↦ w + shift) ''
      ({ w : WeakDual ℝ E | A.mProj p (toStrongDual w) = toStrongDual w } ∩
        toStrongDual ⁻¹' closedBall 0 R) ⊆
      toStrongDual ⁻¹' closedBall 0 (2 * M) := by
    rintro _ ⟨w, ⟨hwP, hwR⟩, rfl⟩
    rw [mem_preimage, mem_closedBall_zero_iff]
    set wS : StrongDual ℝ E := toStrongDual w
    have hwP' : A.mProj p wS = wS := hwP
    have hwR' : ‖wS‖ ≤ R := mem_closedBall_zero_iff.mp hwR
    have hshift : toStrongDual (w + shift) = wS - A.mProj p uS + c • v := by
      ext x; simp [shift, wS, sub_eq_add_neg, add_assoc]
    rw [hshift, A.mProj_norm_eq p]
    have hPv : A.mProj p v = 0 := by
      dsimp only [v]
      rw [map_sub, A.mProj_idem, sub_self]
    have hPpart : A.mProj p (wS - A.mProj p uS + c • v) = wS - A.mProj p uS := by
      rw [map_add, map_sub, map_smul, hwP', A.mProj_idem, hPv, smul_zero, add_zero]
    have hCpart : (wS - A.mProj p uS + c • v) - A.mProj p (wS - A.mProj p uS + c • v) =
        c • v := by
      rw [hPpart]; module
    rw [hCpart, hPpart]
    refine max_le ?_ ?_
    · calc ‖wS - A.mProj p uS‖
        _ ≤ ‖wS‖ + ‖A.mProj p uS‖ := norm_sub_le _ _
        _ ≤ R + ‖uS‖ := add_le_add hwR' (A.mProj_norm_le p uS)
        _ ≤ R + R := add_le_add le_rfl (mem_closedBall_zero_iff.mp huR)
        _ ≤ 2 * M := by linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hv_pos.ne']
  have hmem : u + shift ∈ toStrongDual ⁻¹' closedBall 0 (2 * M) :=
    (WeakDual.isClosed_closedBall 0 (2 * M)).closure_subset
      (closure_mono hsub (image_closure_subset_closure_image hcont ⟨u, hu, rfl⟩))
  rw [mem_preimage, mem_closedBall_zero_iff] at hmem
  have hval : toStrongDual (u + shift) = (1 + c) • v := by
    ext x
    have h1 : toStrongDual (u + shift) x = uS x + (-A.mProj p uS + c • v) x := rfl
    rw [h1]
    have h2 : uS + (-A.mProj p uS + c • v) = (1 + c) • v := by dsimp only [v]; module
    have h2' := congrArg (fun f : StrongDual ℝ E ↦ f x) h2
    exact h2'
  rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at hmem
  have hcalc : (1 + c) * ‖v‖ = ‖v‖ + 2 * M := by
    dsimp only [c]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hv_pos.ne']
  linarith

private lemma mProj_ker_inter_closedBall_isClosed (p : A.Comp) (R : ℝ) :
    IsClosed ({ w : WeakDual ℝ E | A.mProj p (toStrongDual w) = 0 } ∩
      toStrongDual ⁻¹' closedBall 0 R) := by
  have heq : { w : WeakDual ℝ E | A.mProj p (toStrongDual w) = 0 } =
      { w : WeakDual ℝ E | A.mProj (A.compCompl p) (toStrongDual w) = toStrongDual w } := by
    ext w
    simp only [mem_ofPred_eq, A.mProj_compl, sub_eq_self]
  rw [heq]
  exact mProj_range_inter_closedBall_isClosed A (A.compCompl p) R

private lemma eq_of_forall_dual_eq {x y : E} (h : ∀ u : StrongDual ℝ E, u x = u y) : x = y := by
  obtain ⟨u, _, hu⟩ := exists_dual_vector'' ℝ (x - y)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hu
  have h0 : ‖x - y‖ = 0 := by rw [← hu, map_sub, h u, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma mProj_exists_preadjoint [CompleteSpace E] (p : A.Comp) (f : E) :
    ∃ y : E, ∀ u : StrongDual ℝ E, (A.mProj p u) f = u y := by
  by_cases h0 : ∀ u : StrongDual ℝ E, (A.mProj p u) f = 0
  · exact ⟨0, fun u ↦ by rw [map_zero]; exact h0 u⟩
  · push Not at h0
    obtain ⟨u₁, hu₁⟩ := h0
    let C : Set (WeakDual ℝ E) := { u | (A.mProj p (toStrongDual u)) f = 1 }
    have hC_conv : Convex ℝ C := by
      intro u hu v hv a b ha hb hab
      change (A.mProj p (toStrongDual (a • u + b • v))) f = 1
      have heq : toStrongDual (a • u + b • v) = a • toStrongDual u + b • toStrongDual v := by
        ext x; rfl
      rw [heq, map_add, map_smul, map_smul]
      change a * (A.mProj p (toStrongDual u)) f + b * (A.mProj p (toStrongDual v)) f = 1
      rw [hu, hv, mul_one, mul_one, hab]
    let r : ℝ := (2 * (‖f‖ + 1))⁻¹
    have hr_pos : 0 < r := by positivity
    have hC_r : ∀ u ∈ C, r < ‖toStrongDual u‖ := by
      intro u hu
      have h1 : (1 : ℝ) ≤ ‖toStrongDual u‖ * ‖f‖ := by
        calc (1 : ℝ) = |(A.mProj p (toStrongDual u)) f| := by rw [hu, abs_one]
          _ = ‖(A.mProj p (toStrongDual u)) f‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖A.mProj p (toStrongDual u)‖ * ‖f‖ := (A.mProj p (toStrongDual u)).le_opNorm f
          _ ≤ ‖toStrongDual u‖ * ‖f‖ :=
            mul_le_mul_of_nonneg_right (A.mProj_norm_le p _) (norm_nonneg f)
      have h2 : (1 : ℝ) ≤ (‖f‖ + 1) * ‖toStrongDual u‖ := by
        nlinarith [norm_nonneg (toStrongDual u)]
      have h3 : (‖f‖ + 1)⁻¹ ≤ ‖toStrongDual u‖ := (inv_le_iff_one_le_mul₀' (by positivity)).mpr h2
      have h4 : r < (‖f‖ + 1)⁻¹ := by
        dsimp only [r]
        rw [inv_lt_inv₀ (by positivity) (by positivity)]
        linarith [norm_nonneg f]
      exact h4.trans_le h3
    have hC_closed : ∀ R : ℝ, IsClosed (C ∩ toStrongDual ⁻¹' closedBall 0 R) := by
      intro R
      let Aset : Set (WeakDual ℝ E) :=
        ({ w | A.mProj p (toStrongDual w) = toStrongDual w } ∩ toStrongDual ⁻¹' closedBall 0 R) ∩
          { w | w f = 1 }
      let Bset : Set (WeakDual ℝ E) :=
        { w | A.mProj p (toStrongDual w) = 0 } ∩ toStrongDual ⁻¹' closedBall 0 R
      have hA_closed : IsClosed Aset :=
        (mProj_range_inter_closedBall_isClosed A p R).inter
          (isClosed_eq (WeakDual.continuous_eval continuous_id f) continuous_const)
      have hB_closed : IsClosed Bset := mProj_ker_inter_closedBall_isClosed A p R
      have hA_comp : IsCompact Aset :=
        (WeakDual.isCompact_closedBall 0 R).of_isClosed_subset hA_closed
          (inter_subset_left.trans inter_subset_right)
      have hB_comp : IsCompact Bset :=
        (WeakDual.isCompact_closedBall 0 R).of_isClosed_subset hB_closed inter_subset_right
      have heq : C ∩ toStrongDual ⁻¹' closedBall 0 R =
          (fun z : WeakDual ℝ E × WeakDual ℝ E ↦ z.1 + z.2) '' (Aset ×ˢ Bset) := by
        ext u
        constructor
        · rintro ⟨huC, huR⟩
          set uS : StrongDual ℝ E := toStrongDual u
          set w1 : WeakDual ℝ E := StrongDual.toWeakDual (A.mProj p uS)
          set w2 : WeakDual ℝ E := StrongDual.toWeakDual (uS - A.mProj p uS)
          refine ⟨(w1, w2), ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
          · change A.mProj p (A.mProj p uS) = A.mProj p uS
            exact A.mProj_idem p uS
          · rw [mem_preimage, mem_closedBall_zero_iff]
            exact (A.mProj_norm_le p uS).trans (mem_closedBall_zero_iff.mp huR)
          · exact huC
          · change A.mProj p (uS - A.mProj p uS) = 0
            rw [map_sub, A.mProj_idem, sub_self]
          · rw [mem_preimage, mem_closedBall_zero_iff]
            have hle : ‖uS - A.mProj p uS‖ ≤ ‖uS‖ := by
              rw [A.mProj_norm_eq p uS]; exact le_max_right _ _
            exact hle.trans (mem_closedBall_zero_iff.mp huR)
          · change A.mProj p uS + (uS - A.mProj p uS) = uS
            exact add_sub_cancel _ _
        · rintro ⟨⟨w1, w2⟩, ⟨⟨⟨h1P, h1R⟩, h1f⟩, ⟨h2K, h2R⟩⟩, rfl⟩
          set w1S : StrongDual ℝ E := toStrongDual w1
          set w2S : StrongDual ℝ E := toStrongDual w2
          have hsumS : toStrongDual (w1 + w2) = w1S + w2S := by ext x; rfl
          have hPsum : A.mProj p (w1S + w2S) = w1S := by
            rw [map_add, h1P, h2K, add_zero]
          refine ⟨?_, ?_⟩
          · change (A.mProj p (toStrongDual (w1 + w2))) f = 1
            rw [hsumS, hPsum]
            exact h1f
          · rw [mem_preimage, mem_closedBall_zero_iff, hsumS, A.mProj_norm_eq p, hPsum]
            have hsub : (w1S + w2S) - w1S = w2S := by module
            rw [hsub]
            exact max_le (mem_closedBall_zero_iff.mp h1R) (mem_closedBall_zero_iff.mp h2R)
      rw [heq]
      exact ((hA_comp.prod hB_comp).image (continuous_fst.add continuous_snd)).isClosed
    obtain ⟨x, hx⟩ := hC_conv.exists_forall_one_le_re_apply hC_closed hr_pos hC_r
    let u₀ : StrongDual ℝ E := ((A.mProj p u₁) f)⁻¹ • u₁
    have hu₀ : StrongDual.toWeakDual u₀ ∈ C := by
      change (A.mProj p u₀) f = 1
      dsimp only [u₀]
      rw [map_smul]
      change ((A.mProj p u₁) f)⁻¹ * (A.mProj p u₁) f = 1
      exact inv_mul_cancel₀ hu₁
    have hu₀' : (A.mProj p u₀) f = 1 := hu₀
    have hu₀x : 1 ≤ u₀ x := by
      have h := hx (StrongDual.toWeakDual u₀) hu₀
      rw [RCLike.re_to_real] at h
      exact h
    have hu₀x_ne : u₀ x ≠ 0 := by linarith
    have hker : ∀ v : StrongDual ℝ E, (A.mProj p v) f = 0 → v x = 0 := by
      intro v hv
      by_contra hvx
      let t : ℝ := -(u₀ x) / (v x)
      have hmem : StrongDual.toWeakDual (u₀ + t • v) ∈ C := by
        change (A.mProj p (u₀ + t • v)) f = 1
        rw [map_add]
        change (A.mProj p u₀) f + (A.mProj p (t • v)) f = 1
        rw [hu₀', map_smul]
        change 1 + t * (A.mProj p v) f = 1
        rw [hv, mul_zero, add_zero]
      have hle : 1 ≤ (u₀ + t • v) x := by
        have h := hx (StrongDual.toWeakDual (u₀ + t • v)) hmem
        rw [RCLike.re_to_real] at h
        exact h
      have hval : (u₀ + t • v) x = 0 := by
        change u₀ x + t * v x = 0
        dsimp only [t]
        rw [div_mul_cancel₀ _ hvx]; ring
      linarith
    refine ⟨(u₀ x)⁻¹ • x, fun u ↦ ?_⟩
    let v : StrongDual ℝ E := u - ((A.mProj p u) f) • u₀
    have hv : (A.mProj p v) f = 0 := by
      dsimp only [v]
      rw [map_sub]
      change (A.mProj p u) f - (A.mProj p (((A.mProj p u) f) • u₀)) f = 0
      rw [map_smul]
      change (A.mProj p u) f - (A.mProj p u) f * (A.mProj p u₀) f = 0
      rw [hu₀', mul_one, sub_self]
    have hvx : v x = 0 := hker v hv
    have hux : u x = (A.mProj p u) f * u₀ x := by
      have h1 : u x - (A.mProj p u) f * u₀ x = 0 := hvx
      linarith
    rw [map_smul, smul_eq_mul, hux]
    field_simp [hu₀x_ne]

/-- The predual $L$-projection `A.lProj p : E →L[ℝ] E` on a real Banach space `E` whose dual
carries a Dedekind-complete AM-space structure `A : DualAMSpace E`. -/
noncomputable def DualAMSpace.lProj [CompleteSpace E] (p : A.Comp) : E →L[ℝ] E :=
  let g (f : E) : E := Classical.choose (mProj_exists_preadjoint A p f)
  have hg : ∀ (f : E) (u : StrongDual ℝ E), (A.mProj p u) f = u (g f) := fun f ↦
    Classical.choose_spec (mProj_exists_preadjoint A p f)
  LinearMap.mkContinuous
    { toFun := g
      map_add' := fun f₁ f₂ ↦ by
        refine eq_of_forall_dual_eq fun u ↦ ?_
        rw [map_add, ← hg, ← hg, ← hg, map_add]
      map_smul' := fun c f ↦ by
        refine eq_of_forall_dual_eq fun u ↦ ?_
        rw [map_smul, ← hg, ← hg, map_smul]; rfl }
    1 fun f ↦ by
      rw [one_mul]
      obtain ⟨u, hu_norm, hu_val⟩ := exists_dual_vector'' ℝ (g f)
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hu_val
      change ‖g f‖ ≤ ‖f‖
      rw [← hu_val, ← hg]
      calc (A.mProj p u) f
        _ ≤ ‖(A.mProj p u) f‖ := le_abs_self _
        _ ≤ ‖A.mProj p u‖ * ‖f‖ := (A.mProj p u).le_opNorm f
        _ ≤ ‖u‖ * ‖f‖ := mul_le_mul_of_nonneg_right (A.mProj_norm_le p u) (norm_nonneg f)
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hu_norm (norm_nonneg f)
        _ = ‖f‖ := one_mul _

lemma DualAMSpace.mProj_apply_eq [CompleteSpace E] (p : A.Comp) (u : StrongDual ℝ E) (f : E) :
    (A.mProj p u) f = u (A.lProj p f) :=
  Classical.choose_spec (mProj_exists_preadjoint A p f) u

lemma DualAMSpace.lProj_comp [CompleteSpace E] (p q : A.Comp) (f : E) :
    A.lProj p (A.lProj q f) = A.lProj (A.compInf p q) f := by
  refine eq_of_forall_dual_eq fun u ↦ ?_
  rw [← A.mProj_apply_eq, ← A.mProj_apply_eq, ← A.mProj_apply_eq, A.mProj_comp]
  have hcomm : A.compInf q p = A.compInf p q := Subtype.ext (A.inf_comm q.val p.val)
  rw [hcomm]

lemma DualAMSpace.lProj_idem [CompleteSpace E] (p : A.Comp) (f : E) :
    A.lProj p (A.lProj p f) = A.lProj p f := by
  rw [A.lProj_comp]
  have hpp : A.compInf p p = p := Subtype.ext (A.inf_self p.val)
  rw [hpp]

lemma DualAMSpace.lProj_compl [CompleteSpace E] (p : A.Comp) (f : E) :
    A.lProj (A.compCompl p) f = f - A.lProj p f := by
  refine eq_of_forall_dual_eq fun u ↦ ?_
  rw [map_sub, ← A.mProj_apply_eq, ← A.mProj_apply_eq, A.mProj_compl]
  rfl

lemma DualAMSpace.lProj_zero [CompleteSpace E] (f : E) : A.lProj A.compZero f = 0 := by
  refine eq_of_forall_dual_eq fun u ↦ ?_
  rw [map_zero, ← A.mProj_apply_eq, A.mProj_zero]
  rfl

lemma DualAMSpace.lProj_unit [CompleteSpace E] (f : E) : A.lProj A.compUnit f = f := by
  refine eq_of_forall_dual_eq fun u ↦ ?_
  rw [← A.mProj_apply_eq, A.mProj_unit_comp]

lemma DualAMSpace.lProj_add_of_disjoint [CompleteSpace E] {p q : A.Comp}
    (h : A.inf p.val q.val = 0) (f : E) :
    A.lProj (A.compSup p q) f = A.lProj p f + A.lProj q f := by
  refine eq_of_forall_dual_eq fun u ↦ ?_
  rw [map_add, ← A.mProj_apply_eq, ← A.mProj_apply_eq, ← A.mProj_apply_eq,
    A.mProj_add_of_disjoint h]
  rfl

/-- Every predual projection `A.lProj p` is an exact $L$-projection on `E`:
`‖f‖ = ‖A.lProj p f‖ + ‖f - A.lProj p f‖`. -/
theorem DualAMSpace.norm_eq_lProj_add [CompleteSpace E] (p : A.Comp) (f : E) :
    ‖f‖ = ‖A.lProj p f‖ + ‖f - A.lProj p f‖ := by
  refine _root_.le_antisymm ?_ ?_
  · calc ‖f‖ = ‖A.lProj p f + (f - A.lProj p f)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A.lProj p f‖ + ‖f - A.lProj p f‖ := norm_add_le _ _
  · obtain ⟨u₁, hu₁_norm, hu₁_val⟩ := exists_dual_vector'' ℝ (A.lProj p f)
    obtain ⟨u₂, hu₂_norm, hu₂_val⟩ := exists_dual_vector'' ℝ (f - A.lProj p f)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hu₁_val hu₂_val
    let u : StrongDual ℝ E := A.mProj p u₁ + A.mProj (A.compCompl p) u₂
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [A.mProj_norm_eq p u]
      have hP : A.mProj p u = A.mProj p u₁ := by
        dsimp only [u]
        rw [map_add, A.mProj_idem, A.mProj_of_disjoint p.property.2.2, add_zero]
      have hC : u - A.mProj p u = A.mProj (A.compCompl p) u₂ := by
        rw [hP]; dsimp only [u]; module
      rw [hC, hP]
      exact max_le ((A.mProj_norm_le p u₁).trans hu₁_norm)
        ((A.mProj_norm_le (A.compCompl p) u₂).trans hu₂_norm)
    have huf : u f = ‖A.lProj p f‖ + ‖f - A.lProj p f‖ := by
      change (A.mProj p u₁) f + (A.mProj (A.compCompl p) u₂) f =
        ‖A.lProj p f‖ + ‖f - A.lProj p f‖
      rw [A.mProj_apply_eq, A.mProj_apply_eq, A.lProj_compl, hu₁_val, hu₂_val]
    calc ‖A.lProj p f‖ + ‖f - A.lProj p f‖
      _ = u f := huf.symm
      _ ≤ ‖u f‖ := le_abs_self _
      _ ≤ ‖u‖ * ‖f‖ := u.le_opNorm f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hu_norm (norm_nonneg f)
      _ = ‖f‖ := one_mul _

end PredualLProjections

end PaperLib.Analysis.Normed.L1Predual
