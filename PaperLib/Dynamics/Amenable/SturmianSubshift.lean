/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Amenable.CubicalLowerBound

import PaperLib.Dynamics.Amenable.BanachDensity
import PaperLib.Dynamics.Amenable.FullShift
import TauCeti.GroupTheory.Amenable.Int

/-!
# Beatty–Sturmian Hulls and Subshifts of Prescribed Mean Dimension

This module constructs Beatty–Sturmian binary support hulls and closed shift-invariant Sturmian
cube subshifts inside $([0, 1]^d)^{\mathbb{Z}}$, proving that every real number
$\rho \in [0, d]$ is realized as the exact mean topological dimension of a closed
$\mathbb{Z}$-subshift:

1. **Beatty–Sturmian hulls and cube subshifts**: for every slope $\alpha \in \mathbb{R}$, the
   indicator sequence `Dynamics.beattySeq α` generates a closed shift-invariant binary hull
   `Dynamics.beattyHull α`, and `Dynamics.sturmianCubeSubshift d α` consists of configurations in
   $([0, 1]^d)^{\mathbb{Z}}$ supported on some $\omega \in \Omega_\alpha$.
2. **Exact and prescribed mean dimension**: for every $d \in \mathbb{N}$ and $\alpha \in [0, 1]$,
   combining relative upper Banach density on $\mathbb{Z}$, the finite closed sum theorem for
   covering dimension, and cubical slice embeddings yields
   $\mathrm{mdim}(\mathbb{Z} \curvearrowright Y_{d, \alpha}) = d \alpha$
   (`MulAction.meanDim_sturmianCubeSubshift`), hence a closed shift-invariant subshift of mean
   dimension $\rho$ for every $\rho \in [0, d]$ (`MulAction.exists_subshift_meanDim_eq`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Dynamics.beattySeq`, `Dynamics.beattyHull`, `Dynamics.sturmianCubeSubshift`: Beatty–Sturmian
  indicator sequence, support hull, and Sturmian cube subshift.
- `MulAction.sturmianCubeAction`: restricted left-translation action of `Multiplicative ℤ` on
  `Dynamics.sturmianCubeSubshift d α`.

## Main results

- `Dynamics.isClosed_sturmianCubeSubshift`, `Dynamics.smul_mem_sturmianCubeSubshift`,
  `MulAction.continuousConstSMul_sturmianCubeAction`: closedness, shift-invariance, and continuous
  restricted $\mathbb{Z}$-action on $Y_{d, \alpha}$.
- `MulAction.meanDim_sturmianCubeSubshift`, `MulAction.exists_subshift_meanDim_eq`: exact mean
  dimension $\mathrm{mdim}(\mathbb{Z} \curvearrowright Y_{d, \alpha}) = d \alpha$ and existence of
  closed shift-invariant subshifts of $([0, 1]^d)^{\mathbb{Z}}$ with arbitrary prescribed mean
  dimension $\rho \in [0, d]$.

## References

* E. Lindenstrauss and B. Weiss, *Mean topological dimension*, Israel J. Math. **115** (2000),
  1–24.
* [R. Engelking, *General Topology*][engelking1989] (1989), Sigma Series in Pure Mathematics 6,
  Chapters 3 and 7, ISBN 3-88538-006-4, MR1039321.
* Sebastián Donoso, Lei Jin, Alejandro Maass, Yixiao Qiao, *Directional mean dimension and
  continuum-wise expansive $\mathbb{Z}^k$-actions*, arXiv:2108.06308 (2021) (source licensed
  under CC BY 4.0).

## Tags

Sturmian subshift, Beatty sequence, mean topological dimension, prescribed mean dimension,
amenable dynamics
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal Pointwise unitInterval

namespace Dynamics

/-! ### Beatty–Sturmian support hulls and cube subshifts -/

section SturmianCubeSubshift

/-- The Beatty/Sturmian indicator sequence $\omega_\alpha : \mathrm{Multiplicative}\,\mathbb{Z}
\to \mathrm{Bool}$ of slope $\alpha \in \mathbb{R}$, defined by
$\omega_\alpha(n) = \mathrm{true} \iff \lfloor (n + 1)\alpha \rfloor - \lfloor n\alpha \rfloor
= 1$. -/
@[expose] noncomputable def beattySeq (α : ℝ) : Multiplicative ℤ → Bool :=
  fun n ↦ decide (Int.floor (((n.toAdd : ℝ) + 1) * α) - Int.floor ((n.toAdd : ℝ) * α) = 1)

/-- Definitional formula for `Dynamics.beattySeq`. -/
theorem beattySeq_def (α : ℝ) :
    beattySeq α = fun n : Multiplicative ℤ ↦
      decide (Int.floor (((n.toAdd : ℝ) + 1) * α) - Int.floor ((n.toAdd : ℝ) * α) = 1) := rfl

/-- Pointwise evaluation of `Dynamics.beattySeq`. -/
@[simp, grind =]
theorem beattySeq_apply (α : ℝ) (n : Multiplicative ℤ) :
    beattySeq α n =
      decide (Int.floor (((n.toAdd : ℝ) + 1) * α) - Int.floor ((n.toAdd : ℝ) * α) = 1) := rfl

/-- The closed shift-invariant Sturmian support hull
$\Omega_\alpha = \overline{\{g \cdot \omega_\alpha \mid g \in \mathrm{Multiplicative}\,\mathbb{Z}\}}
\subseteq (\mathrm{Multiplicative}\,\mathbb{Z} \to \mathrm{Bool})$. -/
@[expose] noncomputable def beattyHull (α : ℝ) : Set (Multiplicative ℤ → Bool) :=
  let _ : MulAction (Multiplicative ℤ) (Multiplicative ℤ → Bool) :=
    shiftMulAction (Multiplicative ℤ) Bool
  closure (Set.range fun g : Multiplicative ℤ ↦ g • beattySeq α)

/-- Definitional formula for `Dynamics.beattyHull`. -/
theorem beattyHull_def (α : ℝ) :
    beattyHull α =
      let _ : MulAction (Multiplicative ℤ) (Multiplicative ℤ → Bool) :=
        shiftMulAction (Multiplicative ℤ) Bool
      closure (Set.range fun g : Multiplicative ℤ ↦ g • beattySeq α) := rfl

/-- The Sturmian cube subshift $Y_{d, \alpha} \subseteq (\mathrm{Multiplicative}\,\mathbb{Z} \to
\mathrm{Fin}\,d \to [0, 1])$ of configurations supported on some $\omega \in \Omega_\alpha$. -/
@[expose] def sturmianCubeSubshift (d : ℕ) (α : ℝ) : Set (Multiplicative ℤ → Fin d → I) :=
  {x | ∃ ω ∈ beattyHull α, ∀ n : Multiplicative ℤ, ω n = false → x n = 0}

/-- Definitional formula for `Dynamics.sturmianCubeSubshift`. -/
theorem sturmianCubeSubshift_def (d : ℕ) (α : ℝ) :
    sturmianCubeSubshift d α =
      {x | ∃ ω ∈ beattyHull α, ∀ n : Multiplicative ℤ, ω n = false → x n = 0} := rfl

/-- `Dynamics.sturmianCubeSubshift d α` is closed in the product topology. -/
theorem isClosed_sturmianCubeSubshift (d : ℕ) (α : ℝ) :
    IsClosed (sturmianCubeSubshift d α) := by
  let _ : MulAction (Multiplicative ℤ) (Multiplicative ℤ → Bool) :=
    shiftMulAction (Multiplicative ℤ) Bool
  let A : Set ((Multiplicative ℤ → Fin d → I) × (Multiplicative ℤ → Bool)) :=
    (Prod.snd ⁻¹' beattyHull α) ∩
      ⋂ n : Multiplicative ℤ, ({p | p.2 n = true} ∪ {p | p.1 n = 0})
  have h1 : IsClosed (Prod.snd ⁻¹' beattyHull α :
      Set ((Multiplicative ℤ → Fin d → I) × (Multiplicative ℤ → Bool))) :=
    (isClosed_closure (s := Set.range fun g : Multiplicative ℤ ↦
      g • beattySeq α)).preimage continuous_snd
  have hA_closed : IsClosed A := h1.inter <| isClosed_iInter fun n ↦
    (isClosed_eq ((continuous_apply n).comp continuous_snd) continuous_const).union
      (isClosed_eq ((continuous_apply n).comp continuous_fst) continuous_const)
  have heq : sturmianCubeSubshift d α = Prod.fst '' A := by
    ext x; constructor
    · rintro ⟨ω, hω, hsupp⟩
      refine ⟨(x, ω), ⟨hω, Set.mem_iInter.mpr fun n ↦ ?_⟩, rfl⟩
      cases h : ω n <;> [exact Or.inr (hsupp n h); exact Or.inl h]
    · rintro ⟨⟨_, ω⟩, ⟨hω, hmem⟩, rfl⟩
      refine ⟨ω, hω, fun n hfalse ↦ ?_⟩
      rcases Set.mem_iInter.mp hmem n with ht | h0
      · change ω n = true at ht; rw [hfalse] at ht; exact (Bool.false_ne_true ht).elim
      · exact h0
  rw [heq]; exact (hA_closed.isCompact.image continuous_fst).isClosed

/-- `Dynamics.sturmianCubeSubshift d α` is invariant under the shift action of
`Multiplicative ℤ`. -/
theorem smul_mem_sturmianCubeSubshift (d : ℕ) (α : ℝ) (g : Multiplicative ℤ)
    {x : Multiplicative ℤ → Fin d → I} (hx : x ∈ sturmianCubeSubshift d α) :
    @HSMul.hSMul (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I) (Multiplicative ℤ → Fin d → I)
      (@instHSMul (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I)
        (shiftMulAction (Multiplicative ℤ) (Fin d → I)).toSMul) g x ∈
      sturmianCubeSubshift d α := by
  let _ : MulAction (Multiplicative ℤ) (Multiplicative ℤ → Bool) :=
    shiftMulAction (Multiplicative ℤ) Bool
  let _ : ContinuousConstSMul (Multiplicative ℤ) (Multiplicative ℤ → Bool) :=
    continuousConstSMul_shiftMulAction (Multiplicative ℤ) Bool
  obtain ⟨ω, hω, hsupp⟩ := hx
  have hmaps : Set.MapsTo (fun u : Multiplicative ℤ → Bool ↦ g • u)
      (Set.range fun h : Multiplicative ℤ ↦ h • beattySeq α)
      (Set.range fun h : Multiplicative ℤ ↦ h • beattySeq α) := by
    rintro _ ⟨h, rfl⟩; exact ⟨g * h, mul_smul g h (beattySeq α)⟩
  exact ⟨g • ω, hmaps.closure (continuous_const_smul g) hω, fun n hn ↦ hsupp (g⁻¹ * n) hn⟩

private lemma beattySeq_interval_card {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (a : ℤ) (L : ℕ) :
    (((Finset.Ico a (a + L)).filter fun m : ℤ ↦
        beattySeq α (Multiplicative.ofAdd m) = true).card : ℤ) =
      Int.floor (((a + L : ℤ) : ℝ) * α) - Int.floor ((a : ℝ) * α) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hIco : Finset.Ico a (a + (L + 1 : ℕ)) = insert (a + L) (Finset.Ico a (a + L)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : (a + L : ℤ) ∉ (Finset.Ico a (a + L)).filter
        fun m : ℤ ↦ beattySeq α (Multiplicative.ofAdd m) = true := by simp
    rw [hIco, Finset.filter_insert,
      show ((a + (L + 1 : ℕ) : ℤ) : ℝ) = ((a + L : ℤ) : ℝ) + 1 by push_cast; ring]
    by_cases ht : beattySeq α (Multiplicative.ofAdd (a + L)) = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, Finset.card_insert_of_notMem hnot,
        Nat.cast_add, Nat.cast_one, ih]
      simp only [beattySeq_apply, toAdd_ofAdd, decide_eq_true_eq] at ht; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, ih]
      simp only [beattySeq_apply, toAdd_ofAdd, decide_eq_true_eq] at ht
      have hle1 : Int.floor (((a + L : ℤ) : ℝ) * α) ≤
          Int.floor ((((a + L : ℤ) : ℝ) + 1) * α) := Int.floor_mono (by nlinarith)
      have hle2 : Int.floor ((((a + L : ℤ) : ℝ) + 1) * α) ≤
          Int.floor (((a + L : ℤ) : ℝ) * α) + 1 := by
        rw [← Int.floor_add_one]; exact Int.floor_mono (by nlinarith)
      omega

private lemma beattySeq_mem_beattyHull (α : ℝ) : beattySeq α ∈ beattyHull α :=
  subset_closure ⟨1, by
    let _ : MulAction (Multiplicative ℤ) (Multiplicative ℤ → Bool) :=
      shiftMulAction (Multiplicative ℤ) Bool
    exact one_smul (Multiplicative ℤ) (beattySeq α)⟩

private lemma beattyHull_agrees_with_translate {α : ℝ} {ω : Multiplicative ℤ → Bool}
    (hω : ω ∈ beattyHull α) (T : Finset (Multiplicative ℤ)) :
    ∃ g : Multiplicative ℤ, ∀ t ∈ T, ω t = beattySeq α (g⁻¹ * t) := by
  let _ : MulAction (Multiplicative ℤ) (Multiplicative ℤ → Bool) :=
    shiftMulAction (Multiplicative ℤ) Bool
  let U : Set (Multiplicative ℤ → Bool) := {u | ∀ t ∈ T, u t = ω t}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ t ∈ T, (fun u : Multiplicative ℤ → Bool ↦ u t) ⁻¹' {ω t} by ext u; simp [U]]
    exact isOpen_biInter_finset fun t _ ↦ (isOpen_discrete {ω t}).preimage (continuous_apply t)
  obtain ⟨u, huU, g, rfl⟩ := mem_closure_iff.mp hω U hU_open (fun _ _ ↦ rfl)
  exact ⟨g, fun t ht ↦ (huU t ht).symm⟩

private def posIcoFinset (M : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.Ico (0 : ℤ) M).image Multiplicative.ofAdd

private lemma card_posIcoFinset (M : ℕ) : (posIcoFinset M).card = M := by
  rw [posIcoFinset, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective,
    Int.card_Ico, sub_zero, Int.toNat_natCast]

private def negIcoFinset (N : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.Ico (0 : ℤ) N).image fun k : ℤ ↦ Multiplicative.ofAdd (-k)

private lemma card_negIcoFinset (N : ℕ) : (negIcoFinset N).card = N := by
  rw [negIcoFinset, Finset.card_image_of_injective _
      (fun _ _ h ↦ neg_injective (Multiplicative.ofAdd.injective h)),
    Int.card_Ico, sub_zero, Int.toNat_natCast]

private lemma mem_negIcoFinset_iff {N : ℕ} {x : Multiplicative ℤ} :
    x ∈ negIcoFinset N ↔ ∃ k ∈ Finset.Ico (0 : ℤ) N, Multiplicative.ofAdd (-k) = x :=
  Finset.mem_image

private lemma beattySeq_finset_card_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (S : Finset (Multiplicative ℤ)) {ε : ℝ} (M : ℕ) (hM : 0 < M)
    (hinv : Group.IsFolnerInvariant (posIcoFinset M) ε S) :
    ∀ g : Multiplicative ℤ,
      ((S.filter fun s ↦ beattySeq α (g⁻¹ * s) = true).card : ℝ) ≤
        (α + 1 / (M : ℝ) + ε) * (S.card : ℝ) := by
  classical
  intro g
  let A : Set (Multiplicative ℤ) := {x | beattySeq α x = true}
  let F₁ : Finset (Multiplicative ℤ) := posIcoFinset M
  have h1F₁ : (1 : Multiplicative ℤ) ∈ F₁ :=
    Finset.mem_image.mpr ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, Int.natCast_pos.mpr hM⟩, by simp⟩
  have hF₁ : F₁.Nonempty := ⟨1, h1F₁⟩
  have hinv' : Group.IsFolnerInvariant (insert 1 F₁) ε S := by
    rwa [Finset.insert_eq_of_mem h1F₁]
  -- Step 1: Bound the upper Banach density of `A` along the block `F₁ = [0, M)`.
  have hub_le : MulAction.upperBanachDensityOn (Multiplicative ℤ) A F₁ ≤ α + 1 / (M : ℝ) := by
    rw [MulAction.upperBanachDensityOn_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    rw [MulAction.orbitDensity_def]
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hF₁_card : F₁.card = M := card_posIcoFinset M
    have hfin : {h : Multiplicative ℤ | h ∈ F₁ ∧ h • y ∈ A}.Finite :=
      F₁.finite_toSet.subset fun _ hh ↦ hh.1
    have hncard : ({h : Multiplicative ℤ | h ∈ F₁ ∧ h • y ∈ A}.ncard : ℝ) =
        (((Finset.Ico y.toAdd (y.toAdd + M)).filter fun m : ℤ ↦
          beattySeq α (Multiplicative.ofAdd m) = true).card : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ hfin]; norm_cast
      refine Finset.card_bij (fun h _ ↦ h.toAdd + y.toAdd)
        (fun h hh ↦ by
          obtain ⟨hhF, hhA⟩ := hfin.mem_toFinset.mp hh
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hhF
          rw [Finset.mem_Ico] at hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by simp; omega, by simp; omega⟩, ?_⟩
          have heq : Multiplicative.ofAdd k * y = Multiplicative.ofAdd (k + y.toAdd) :=
            Multiplicative.toAdd.injective (by simp)
          have hmem : Multiplicative.ofAdd k * y ∈ A := hhA
          rw [heq] at hmem; exact hmem)
        (fun _ _ _ _ h ↦ Multiplicative.toAdd.injective (by omega))
        (fun m hm ↦ by
          obtain ⟨hmI, hmB⟩ := Finset.mem_filter.mp hm; rw [Finset.mem_Ico] at hmI
          refine ⟨Multiplicative.ofAdd (m - y.toAdd), hfin.mem_toFinset.mpr
            ⟨Finset.mem_image.mpr ⟨m - y.toAdd, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩, ?_⟩,
            by simp⟩
          have heq : Multiplicative.ofAdd (m - y.toAdd) * y = Multiplicative.ofAdd m :=
            Multiplicative.toAdd.injective (by simp)
          change Multiplicative.ofAdd (m - y.toAdd) * y ∈ A; rw [heq]; exact hmB)
    rw [hF₁_card, hncard, div_le_iff₀ hM_pos]
    have hcard_real : (((Finset.Ico y.toAdd (y.toAdd + M)).filter fun m : ℤ ↦
        beattySeq α (Multiplicative.ofAdd m) = true).card : ℝ) =
        (Int.floor (((y.toAdd + M : ℤ) : ℝ) * α) : ℝ) - (Int.floor ((y.toAdd : ℝ) * α) : ℝ) := by
      exact_mod_cast beattySeq_interval_card h0 h1 y.toAdd M
    rw [hcard_real]
    have hfl1 := Int.floor_le (((y.toAdd + M : ℤ) : ℝ) * α)
    have hfl2 := Int.sub_one_lt_floor ((y.toAdd : ℝ) * α)
    have hcast : ((y.toAdd + M : ℤ) : ℝ) * α = (y.toAdd : ℝ) * α + (M : ℝ) * α := by
      push_cast; ring
    have hmul : (α + 1 / (M : ℝ)) * (M : ℝ) = (M : ℝ) * α + 1 := by field_simp [hM_pos.ne']
    linarith
  -- Step 2: Apply the Fubini orbit-density inequality along the Følner set `S`.
  have horb := MulAction.orbitDensity_lt_upperBanachDensityOn_add A hF₁ hinv' g⁻¹
  have hSnemp : S.Nonempty := (Group.isFolnerInvariant_iff.mp hinv).1
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSnemp.card_pos
  rw [MulAction.orbitDensity_def, div_lt_iff₀ hS_pos] at horb
  have hfinS : {s : Multiplicative ℤ | s ∈ S ∧ s • g⁻¹ ∈ A}.Finite :=
    S.finite_toSet.subset fun _ hs ↦ hs.1
  have hS_eq : ({s : Multiplicative ℤ | s ∈ S ∧ s • g⁻¹ ∈ A}.ncard : ℝ) =
      ((S.filter fun s ↦ beattySeq α (g⁻¹ * s) = true).card : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hfinS]; congr 2; ext s
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, A, smul_eq_mul,
      mul_comm s g⁻¹]
  rw [hS_eq] at horb
  nlinarith

end SturmianCubeSubshift

end Dynamics

namespace MulAction

/-! ### Exact and prescribed mean dimension of Sturmian cube subshifts -/

section PrescribedMeanDimension

/-- Restricted shift action of `Multiplicative ℤ` on `Dynamics.sturmianCubeSubshift d α`. -/
@[expose, instance_reducible]
def sturmianCubeAction (d : ℕ) (α : ℝ) :
    MulAction (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift d α) :=
  let _ : MulAction (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I) :=
    Dynamics.shiftMulAction (Multiplicative ℤ) (Fin d → I)
  { smul g y := ⟨g • y.val, Dynamics.smul_mem_sturmianCubeSubshift d α g y.property⟩
    one_smul y := Subtype.ext (one_smul (Multiplicative ℤ) y.val)
    mul_smul g h y := Subtype.ext (mul_smul g h y.val) }

/-- The restricted shift action `MulAction.sturmianCubeAction d α` is continuous for every fixed
group element. -/
theorem continuousConstSMul_sturmianCubeAction (d : ℕ) (α : ℝ) :
    @ContinuousConstSMul (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift d α) _
      (sturmianCubeAction d α).toSMul := by
  let _ : MulAction (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I) :=
    Dynamics.shiftMulAction (Multiplicative ℤ) (Fin d → I)
  let _ : ContinuousConstSMul (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I) :=
    Dynamics.continuousConstSMul_shiftMulAction (Multiplicative ℤ) (Fin d → I)
  let _ : MulAction (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift d α) :=
    sturmianCubeAction d α
  exact ⟨fun g ↦ Continuous.subtype_mk
    ((@continuous_const_smul (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I) _ _ _ g).comp
      continuous_subtypeVal) _⟩

private lemma hasCoveringDimLE_sturmian_projection (d : ℕ) {α : ℝ}
    (T : Finset (Multiplicative ℤ)) (B : ℕ)
    (hB : ∀ g : Multiplicative ℤ,
      (T.filter fun t ↦ Dynamics.beattySeq α (g⁻¹ * t) = true).card ≤ B) :
    HasCoveringDimLE
      ((fun y : Dynamics.sturmianCubeSubshift d α ↦ fun t : T ↦ y.val t.val) ''
        (Set.univ : Set (Dynamics.sturmianCubeSubshift d α))) (B * d) := by
  classical
  let K : Set (T → Fin d → I) :=
    (fun y : Dynamics.sturmianCubeSubshift d α ↦ fun t : T ↦ y.val t.val) '' Set.univ
  let L : Finset (T → Bool) := Finset.univ.filter fun pat : T → Bool ↦
    (Finset.univ.filter fun t : T ↦ pat t = true).card ≤ B
  let P : L → Set (T → Fin d → I) := fun pat ↦
    {w : T → Fin d → I | ∀ t : T, pat.val t = false → w t = 0}
  -- Step 1: Each support-pattern slice `P pat` is closed of covering dimension at most `B * d`.
  have hP_closed : ∀ pat : L, IsClosed (P pat) := fun pat ↦ by
    rw [show P pat = ⋂ t : T, ⋂ _ : pat.val t = false, {w : T → Fin d → I | w t = 0} by
      ext w; simp [P]]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply t) continuous_const
  have hP_dim : ∀ pat : L, HasCoveringDimLE (P pat) (B * d) := fun pat ↦ by
    let supp : Finset T := Finset.univ.filter fun t : T ↦ pat.val t = true
    let e : (P pat) ≃ₜ (supp → Fin d → I) :=
      { toFun := fun w t ↦ w.val t.val
        invFun := fun u ↦ ⟨fun t ↦ if ht : t ∈ supp then u ⟨t, ht⟩ else 0,
          fun t hfalse ↦ dite_eq_right_iff.mpr fun ht ↦ by simp [supp, hfalse] at ht⟩
        left_inv := fun w ↦ Subtype.ext <| funext fun t ↦ by
          by_cases ht : t ∈ supp
          · simp [ht]
          · have hfalse : pat.val t = false := by
              cases h : pat.val t
              · rfl
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩) ht
            simp [ht, w.property t hfalse]
        right_inv := fun u ↦ funext fun t ↦ by simp [t.property]
        continuous_toFun :=
            continuous_pi fun t ↦ (continuous_apply t.val).comp continuous_subtypeVal
        continuous_invFun := (continuous_pi fun t ↦ by
          by_cases ht : t ∈ supp
          · simp only [ht, ↓reduceDIte]; exact continuous_apply (⟨t, ht⟩ : supp)
          · simp only [ht, ↓reduceDIte]; exact continuous_const).subtype_mk _ }
    have hdim_supp : HasCoveringDimLE (supp → Fin d → I) (supp.card * d) := by
      simpa only [Fintype.card_coe] using Dynamics.hasCoveringDimLE_pi_fin_cube (α := supp) d
    exact (e.hasCoveringDimLE (B * d)).mpr
      (hdim_supp.mono (Nat.mul_le_mul_right d (Finset.mem_filter.mp pat.property).2))
  -- Step 2: Every configuration in `K` lies in `P pat` for a pattern `pat ∈ L` from `beattyHull`.
  have hKU : K ⊆ ⋃ pat : L, P pat := by
    rintro w ⟨y, -, rfl⟩; obtain ⟨ω, hω, hsupp⟩ := y.property
    obtain ⟨g, hg⟩ := Dynamics.beattyHull_agrees_with_translate hω T
    let pat : T → Bool := fun t ↦ ω t.val
    have hpat_card : (Finset.univ.filter fun t : T ↦ pat t = true).card ≤ B := by
      have heq := Finset.card_bij (s := Finset.univ.filter fun t : T ↦ pat t = true)
        (t := T.filter fun t ↦ Dynamics.beattySeq α (g⁻¹ * t) = true) (fun t _ ↦ t.val)
        (fun t ht ↦ by
          rw [Finset.mem_filter] at ht ⊢; exact ⟨t.property, by rw [← hg t.val t.property]; exact
              ht.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun t ht ↦ by
          rw [Finset.mem_filter] at ht
          exact ⟨⟨t, ht.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [pat]; rw [hg t ht.1]; exact ht.2⟩, rfl⟩)
      rw [heq]; exact hB g
    exact Set.mem_iUnion.mpr ⟨⟨pat, Finset.mem_filter.mpr ⟨Finset.mem_univ pat, hpat_card⟩⟩,
      fun t hfalse ↦ hsupp t.val hfalse⟩
  -- Step 3: Apply the finite closed sum theorem to bound the covering dimension of `K`.
  have hK_closed : IsClosed K := by
    have : CompactSpace (Dynamics.sturmianCubeSubshift d α) :=
      isCompact_iff_compactSpace.mp (Dynamics.isClosed_sturmianCubeSubshift d α).isCompact
    exact (isCompact_univ.image (continuous_pi fun t : T ↦
      (continuous_apply t.val).comp continuous_subtypeVal)).isClosed
  exact hK_closed.hasCoveringDimLE_of_subset hKU <|
    hasCoveringDimLE_of_finite_closed_cover
      (fun pat : L ↦ (hP_closed pat).preimage continuous_subtypeVal)
      (Set.eq_univ_of_forall fun u ↦ by
        obtain ⟨pat, hpat⟩ := Set.mem_iUnion.mp u.property; exact Set.mem_iUnion.mpr ⟨pat, hpat⟩)
      (fun pat : L ↦ ((Set.subtypePreimageHomeomorph (Set.subset_iUnion P pat)).hasCoveringDimLE
        (B * d)).mpr (hP_dim pat))

private lemma isFolnerInvariant_image_inv {F S : Finset (Multiplicative ℤ)} {ε : ℝ}
    (hinv : Group.IsFolnerInvariant (F.image (·⁻¹)) ε S) :
    Group.IsFolnerInvariant F ε (S.image (·⁻¹)) := by
  classical
  obtain ⟨hSn, hS_gt⟩ := Group.isFolnerInvariant_iff.mp hinv
  refine Group.isFolnerInvariant_iff.mpr ⟨hSn.image _, fun hF ↦ ?_⟩
  rw [Finset.card_image_of_injective S inv_injective]
  have himg_eq : (fun x : Multiplicative ℤ ↦ x⁻¹) ''
      (⋂ g ∈ F.image (·⁻¹), g • (S : Set (Multiplicative ℤ))) =
      ⋂ h ∈ F, h • ((S.image (·⁻¹) : Finset (Multiplicative ℤ)) : Set (Multiplicative ℤ)) := by
    ext y; simp only [Set.mem_image, Set.mem_iInter, Set.mem_smul_set_iff_inv_smul_mem,
      Finset.mem_coe, smul_eq_mul]
    exact ⟨fun ⟨x, hx, he⟩ h hh ↦ by
      have hx' := hx h⁻¹ (Finset.mem_image.mpr ⟨h, hh, rfl⟩); rw [inv_inv] at hx'
      exact he ▸ Finset.mem_image.mpr ⟨h * x, hx', by rw [mul_inv_rev, mul_comm]⟩,
      fun hy ↦ ⟨y⁻¹, fun g hg ↦ by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨s, hs, hsEq⟩ := Finset.mem_image.mp (hy h hh)
        have h1' := congrArg Inv.inv hsEq; rw [inv_inv, mul_inv_rev, inv_inv] at h1'
        rw [inv_inv, mul_comm]; exact h1' ▸ hs, inv_inv y⟩⟩
  have hlt := hS_gt (hF.image _)
  rwa [← Set.ncard_image_of_injective _ inv_injective, himg_eq] at hlt

private lemma meanDim_sturmianCubeSubshift_le (d : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    @meanDim (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift d α) _ _
      (sturmianCubeAction d α) ≤ ENNReal.ofReal ((d : ℝ) * α) := by
  classical
  let _ : MulAction (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift d α) :=
    sturmianCubeAction d α
  have hρ0 : 0 ≤ (d : ℝ) * α := mul_nonneg (Nat.cast_nonneg d) h0
  refine ENNReal.le_of_forall_pos_le_add fun δn hδn _ ↦ ?_
  have hδ_pos : (0 : ℝ) < δn := NNReal.coe_pos.mpr hδn
  have hM_pos : 0 < (d : ℝ) * α + (δn : ℝ) := by linarith
  have hlt : HasMeanDimLT (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift d α)
      ((d : ℝ) * α + (δn : ℝ)) := by
    refine ⟨hM_pos.le, (δn : ℝ) / 2, half_pos hδ_pos, fun 𝒰 h𝒰o h𝒰c ↦ ?_⟩
    -- Step 1: Extract projective window `E`, block length `M`, and Følner tolerance `ε₀`.
    obtain ⟨E, h1E, hbound⟩ := coverDim_finsetCoverJoin_shift_cube_le d
      (Dynamics.isClosed_sturmianCubeSubshift d α).isCompact
      (fun g _ hy ↦ Dynamics.smul_mem_sturmianCubeSubshift d α g hy) h𝒰o h𝒰c
    let δ : ℝ := (δn : ℝ) / 4
    have hδ : 0 < δ := by positivity
    let d1 : ℝ := (d : ℝ) + 1
    have hd1_pos : 0 < d1 := by positivity
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (2 * d1 / δ)
    have hM_pos' : 0 < M := by
      by_contra h0M; rw [Nat.eq_zero_of_not_pos h0M, Nat.cast_zero] at hM_gt
      linarith [show (0 : ℝ) < 2 * d1 / δ by positivity]
    let ε₀ : ℝ := δ / (2 * d1 * ((E.card : ℝ) + 1))
    have hε₀ : 0 < ε₀ := by positivity
    let K₀ : Finset (Multiplicative ℤ) := E.image (·⁻¹) ∪ (Dynamics.posIcoFinset M).image (·⁻¹)
    obtain ⟨F, -, ε', hε'_pos, _, hF_big⟩ :=
      Group.exists_isFolnerInvariant_card_gt K₀ hε₀ (4 / (δn : ℝ))
    refine ⟨F, ε', hε'_pos, fun S hSnemp hinv ↦ ?_⟩
    have hS_pair := hF_big (Group.isFolnerInvariant_iff.mpr ⟨hSnemp, hinv⟩)
    have hS_inv := hS_pair.1
    -- Step 2: Bound the thickened boundary `T \ S⁻¹` and Beatty support counts on `T`.
    let T : Finset (Multiplicative ℤ) := S.biUnion fun s ↦ E.image fun e ↦ s⁻¹ * e
    have hinv_E := hS_inv.of_subset Finset.subset_union_left
    have hT_card := Dynamics.card_mul_finset_le E S (ε := ε₀) h1E fun e he ↦ by
      have hlt := hinv_E.ncard_sdiff_lt (Finset.mem_image.mpr ⟨1, h1E, inv_one⟩)
        (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      rw [← Finset.coe_smul_finset, ← Finset.coe_sdiff, Set.ncard_coe_finset] at hlt; exact hlt.le
    have hinv_Sinv := isFolnerInvariant_image_inv (hS_inv.of_subset Finset.subset_union_right)
    let Sinv : Finset (Multiplicative ℤ) := S.image (·⁻¹)
    have hSinv_sub : Sinv ⊆ T := fun x hx ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨1, h1E, by simp⟩⟩
    have hSinv_card : Sinv.card = S.card := Finset.card_image_of_injective S inv_injective
    have hTsdiff_le : ((T \ Sinv).card : ℝ) ≤ (E.card : ℝ) * ε₀ * (S.card : ℝ) := by
      have hadd : ((T \ Sinv).card : ℝ) + (Sinv.card : ℝ) = (T.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hSinv_sub
      rw [hSinv_card] at hadd; linarith
    let B : ℕ := Nat.floor ((α + 1 / (M : ℝ) + ε₀ + (E.card : ℝ) * ε₀) * (S.card : ℝ))
    have hB_bound : ∀ g : Multiplicative ℤ,
        (T.filter fun t ↦ Dynamics.beattySeq α (g⁻¹ * t) = true).card ≤ B := fun g ↦ by
      have hsplit : (T.filter fun t ↦ Dynamics.beattySeq α (g⁻¹ * t) = true).card ≤
          (Sinv.filter fun t ↦ Dynamics.beattySeq α (g⁻¹ * t) = true).card + (T \ Sinv).card :=
        (Finset.card_le_card fun t ht ↦ by
          obtain ⟨htT, htB⟩ := Finset.mem_filter.mp ht
          exact if htS : t ∈ Sinv then Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htS, htB⟩)
          else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨htT, htS⟩)).trans
          (Finset.card_union_le _ _)
      have hSinv_le := Dynamics.beattySeq_finset_card_le h0 h1 Sinv M hM_pos' hinv_Sinv g
      rw [hSinv_card] at hSinv_le
      have h1' : ((T.filter fun t ↦ Dynamics.beattySeq α (g⁻¹ * t) = true).card : ℝ) ≤
          ((Sinv.filter fun t ↦ Dynamics.beattySeq α (g⁻¹ * t) = true).card : ℝ) +
            ((T \ Sinv).card : ℝ) := by exact_mod_cast hsplit
      exact Nat.le_floor (by linarith)
    -- Step 3: Convert the projection covering-dimension bound `B * d` into `HasMeanDimLT`.
    have hB_le : (B : ℝ) ≤ (α + 1 / (M : ℝ) + ε₀ + (E.card : ℝ) * ε₀) * (S.card : ℝ) :=
      Nat.floor_le (by positivity)
    have hM_bound : (d : ℝ) * (1 / (M : ℝ)) ≤ δ / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr hM_pos') (by norm_num : (0 : ℝ) < 2)]
      nlinarith [(div_lt_iff₀ hδ).mp hM_gt, show (d : ℝ) ≤ d1 by dsimp [d1]; linarith]
    have hε_bound : (d : ℝ) * (ε₀ + (E.card : ℝ) * ε₀) ≤ δ / 2 := by
      have hE1_pos : (0 : ℝ) < (E.card : ℝ) + 1 := by positivity
      have hfac : (d : ℝ) * (1 + (E.card : ℝ)) ≤ d1 * ((E.card : ℝ) + 1) := by
        dsimp [d1]; nlinarith
      calc (d : ℝ) * (ε₀ + (E.card : ℝ) * ε₀) = ((d : ℝ) * (1 + (E.card : ℝ))) * ε₀ := by ring
        _ ≤ (d1 * ((E.card : ℝ) + 1)) * ε₀ := by gcongr
        _ = δ / 2 := by dsimp [ε₀]; field_simp [hd1_pos.ne', hE1_pos.ne']
    have hD_le : ((B * d : ℕ) : ℝ) ≤ ((d : ℝ) * α + δ) * (S.card : ℝ) := by
      push_cast
      calc (B : ℝ) * (d : ℝ)
          ≤ ((α + 1 / (M : ℝ) + ε₀ + (E.card : ℝ) * ε₀) * (S.card : ℝ)) * (d : ℝ) := by gcongr
        _ = ((d : ℝ) * α + (d : ℝ) * (1 / (M : ℝ)) +
              (d : ℝ) * (ε₀ + (E.card : ℝ) * ε₀)) * (S.card : ℝ) := by ring
        _ ≤ ((d : ℝ) * α + δ / 2 + δ / 2) * (S.card : ℝ) := by gcongr
        _ = ((d : ℝ) * α + δ) * (S.card : ℝ) := by ring
    have hcov : (Dynamics.coverDim (Dynamics.finsetCoverJoin (Multiplicative ℤ) S 𝒰) : ℝ) ≤
        ((B * d : ℕ) : ℝ) + 1 := by
      exact_mod_cast hbound S (B * d) (hasCoveringDimLE_sturmian_projection d T B hB_bound)
    have h1_lt : (1 : ℝ) < ((δn : ℝ) / 4) * (S.card : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hS_pair.2; linarith
    dsimp [δ] at hD_le; linarith
  calc meanDim (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift d α)
      ≤ ENNReal.ofReal ((d : ℝ) * α + (δn : ℝ)) :=
        ((meanDim_lt_ofReal_iff_of_pos hM_pos).mpr hlt).le
    _ = ENNReal.ofReal ((d : ℝ) * α) + (δn : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add hρ0 hδ_pos.le, ENNReal.ofReal_coe_nnreal]

private lemma isFolnerInvariant_neg_Ico (F : Finset (Multiplicative ℤ)) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN_pos : 0 < N)
    (hN_eps : (2 * ((F.sup (fun g ↦ g.toAdd.natAbs) : ℕ) : ℝ) * (F.card : ℝ) + 1) / ε <
      (N : ℝ)) :
    Group.IsFolnerInvariant F ε (Dynamics.negIcoFinset N) := by
  let R : ℕ := F.sup (fun g ↦ g.toAdd.natAbs)
  let S : Finset (Multiplicative ℤ) := Dynamics.negIcoFinset N
  have hSnemp : S.Nonempty :=
    ⟨1, Dynamics.mem_negIcoFinset_iff.mpr
      ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, Int.natCast_pos.mpr hN_pos⟩, by simp⟩⟩
  have hS_card : S.card = N := Dynamics.card_negIcoFinset N
  refine Group.isFolnerInvariant_iff.mpr ⟨hSnemp, fun hFnemp ↦ ?_⟩
  let core : Finset (Multiplicative ℤ) :=
    (Finset.Ico (R : ℤ) ((N : ℤ) - R)).image (fun k : ℤ ↦ Multiplicative.ofAdd (-k))
  have hcore_sub : (core : Set (Multiplicative ℤ)) ⊆
      ⋂ g ∈ F, g • (S : Set (Multiplicative ℤ)) := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [Finset.mem_Ico] at hk; refine Set.mem_iInter₂.mpr fun g hg ↦ ?_
    rw [Set.mem_smul_set_iff_inv_smul_mem, Finset.mem_coe, Dynamics.mem_negIcoFinset_iff]
    have hgR : g.toAdd.natAbs ≤ R :=
      Finset.le_sup (f := fun h : Multiplicative ℤ ↦ h.toAdd.natAbs) hg
    refine ⟨k + g.toAdd, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    apply Multiplicative.toAdd.injective; change -(k + g.toAdd) = -g.toAdd + -k; ring
  have hncard_ge : core.card ≤ (⋂ g ∈ F, g • (S : Set (Multiplicative ℤ))).ncard := by
    rw [← Set.ncard_coe_finset core]
    exact Set.ncard_le_ncard hcore_sub
      (((hFnemp.choose • S : Finset (Multiplicative ℤ)).finite_toSet).subset fun x hx ↦ by
        simpa only [Finset.coe_smul_finset] using
          Set.mem_iInter₂.mp hx hFnemp.choose hFnemp.choose_spec)
  have hcore_card : (N : ℝ) - 2 * (R : ℝ) ≤ (core.card : ℝ) := by
    rw [Finset.card_image_of_injective _
      (fun _ _ h ↦ neg_injective (Multiplicative.ofAdd.injective h)), Int.card_Ico]
    by_cases h2R : 2 * R ≤ N
    · rw [show ((N : ℤ) - (R : ℤ) - (R : ℤ)).toNat = N - 2 * R by omega,
        Nat.cast_sub h2R, Nat.cast_mul, Nat.cast_two]
    · push Not at h2R
      have : (N : ℝ) < 2 * (R : ℝ) := by exact_mod_cast h2R
      linarith [Nat.cast_nonneg (α := ℝ) ((N : ℤ) - (R : ℤ) - (R : ℤ)).toNat]
  have hF_ge : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hFnemp
  have hN_eps' : 2 * (R : ℝ) * (F.card : ℝ) + 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_eps
  have hR_le : 2 * (R : ℝ) ≤ 2 * (R : ℝ) * (F.card : ℝ) := by nlinarith
  have hncard_real : (core.card : ℝ) ≤
      (((⋂ g ∈ F, g • (S : Set (Multiplicative ℤ))).ncard : ℕ) : ℝ) := Nat.cast_le.mpr hncard_ge
  rw [hS_card]; linarith

private lemma meanDim_sturmianCubeSubshift_ge (d : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ENNReal.ofReal ((d : ℝ) * α) ≤
      @meanDim (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift d α) _ _
        (sturmianCubeAction d α) := by
  classical
  let _ : MulAction (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift d α) :=
    sturmianCubeAction d α
  -- Step 1: Assume `meanDim < d * α` and pull back the unit-cube cover `𝒰₀` at coordinate `1`.
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨_, γ, hγ, hspec⟩ := (meanDim_lt_ofReal_iff TauCeti.hasFoelnerSets_multiplicative_int
    (mul_nonneg (Nat.cast_nonneg d) h0)).mp hlt
  let 𝒰₀ : Finset (Set (Dynamics.sturmianCubeSubshift d α)) :=
    (Dynamics.unitCubeCover d).image fun U ↦ {y | y.val 1 ∈ U}
  have h𝒰₀o : ∀ U ∈ 𝒰₀, IsOpen U := fun U hU ↦ by
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hU
    exact (Dynamics.isOpen_mem_unitCubeCover hW).preimage
      ((continuous_apply 1).comp continuous_subtypeVal)
  have h𝒰₀c : (⋃ U ∈ 𝒰₀, U) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨W, hW, hyW⟩ := Set.mem_iUnion₂.mp
      (Dynamics.iUnion_unitCubeCover_eq_univ d ▸ Set.mem_univ (y.val 1))
    exact Set.mem_iUnion₂.mpr ⟨{z | z.val 1 ∈ W}, Finset.mem_image_of_mem _ hW, hyW⟩
  obtain ⟨F, ε, hε, hF⟩ := hspec 𝒰₀ h𝒰₀o h𝒰₀c
  -- Step 2: Construct a long negative-interval Følner set `S` and its Beatty support slice `A`.
  let R : ℕ := F.sup (fun g ↦ g.toAdd.natAbs)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max ((2 * (R : ℝ) * (F.card : ℝ) + 1) / ε)
    (((d : ℝ) + 1) / γ))
  have hN_pos : 0 < N := by
    by_contra h0N; rw [Nat.eq_zero_of_not_pos h0N, Nat.cast_zero] at hN_gt
    linarith [le_max_right ((2 * (R : ℝ) * (F.card : ℝ) + 1) / ε) (((d : ℝ) + 1) / γ),
      show (0 : ℝ) < ((d : ℝ) + 1) / γ by positivity]
  let S : Finset (Multiplicative ℤ) := Dynamics.negIcoFinset N
  have hS_card : S.card = N := Dynamics.card_negIcoFinset N
  let A : Finset (Multiplicative ℤ) := S.filter fun s ↦ Dynamics.beattySeq α s⁻¹ = true
  have hA_card_ge : (N : ℝ) * α - 1 ≤ (A.card : ℝ) := by
    have hEq := Finset.card_bij (s := A)
      (t := (Finset.Ico (0 : ℤ) N).filter fun k : ℤ ↦
        Dynamics.beattySeq α (Multiplicative.ofAdd k) = true)
      (fun s _ ↦ (-s.toAdd : ℤ))
      (fun s hs ↦ by
        obtain ⟨hsS, hsB⟩ := Finset.mem_filter.mp hs
        obtain ⟨k, hk, rfl⟩ := Dynamics.mem_negIcoFinset_iff.mp hsS
        have hinv_eq : (Multiplicative.ofAdd (-k))⁻¹ = Multiplicative.ofAdd k := by
          rw [← ofAdd_neg, neg_neg]
        exact Finset.mem_filter.mpr ⟨by simpa using hk, by simpa [hinv_eq] using hsB⟩)
      (fun _ _ _ _ h ↦ Multiplicative.toAdd.injective (by omega))
      (fun k hk ↦ by
        obtain ⟨hkI, hkB⟩ := Finset.mem_filter.mp hk
        have hinv_eq : (Multiplicative.ofAdd (-k))⁻¹ = Multiplicative.ofAdd k := by
          rw [← ofAdd_neg, neg_neg]
        exact ⟨Multiplicative.ofAdd (-k),
          Finset.mem_filter.mpr ⟨Dynamics.mem_negIcoFinset_iff.mpr ⟨k, hkI, rfl⟩,
            by rwa [hinv_eq]⟩, by simp⟩)
    rw [hEq]
    have hcard_real : (((Finset.Ico (0 : ℤ) N).filter fun k : ℤ ↦
        Dynamics.beattySeq α (Multiplicative.ofAdd k) = true).card : ℝ) =
        (Int.floor ((N : ℝ) * α) : ℝ) := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (Dynamics.beattySeq_interval_card h0 h1 0 N)
    rw [hcard_real]; exact (Int.sub_one_lt_floor ((N : ℝ) * α)).le
  -- Step 3: Embed the `A.card * d`-cube inside `Y_{d, α}` and apply the cubical lower bound.
  have hS_inv := isFolnerInvariant_neg_Ico F hε hN_pos ((le_max_left _ _).trans_lt hN_gt)
  obtain ⟨hSnemp, hinv⟩ := Group.isFolnerInvariant_iff.mp hS_inv
  have hlt_S := hF S hSnemp hinv
  have hcube : ∀ w : A → Fin d → I,
      (fun g j ↦ if hg : g⁻¹ ∈ A then w ⟨g⁻¹, hg⟩ j else 0) ∈
        Dynamics.sturmianCubeSubshift d α := fun w ↦
    ⟨Dynamics.beattySeq α, Dynamics.beattySeq_mem_beattyHull α, fun g hfalse ↦ funext fun _ ↦ by
      have hnot : g⁻¹ ∉ A := fun hgA ↦ by
        have ht : Dynamics.beattySeq α g = true := by simpa using (Finset.mem_filter.mp hgA).2
        rw [hfalse] at ht; exact Bool.false_ne_true ht
      simp [hnot]⟩
  have hge_S : (A.card : ℝ) * (d : ℝ) + 1 ≤
      (Dynamics.coverDim (Dynamics.finsetCoverJoin (Multiplicative ℤ) S 𝒰₀) : ℝ) := by
    exact_mod_cast coverDim_finsetCoverJoin_cube_ge_of_subset d
      (fun g _ hy ↦ Dynamics.smul_mem_sturmianCubeSubshift d α g hy)
      S A (Finset.filter_subset _ S) hcube
  have hN_gamma' := (div_lt_iff₀ hγ).mp ((le_max_right _ _).trans_lt hN_gt)
  have hd_ge := mul_le_mul_of_nonneg_right hA_card_ge (Nat.cast_nonneg d)
  rw [hS_card] at hlt_S; nlinarith

/-- **Exact mean dimension of the Sturmian cube subshift**: for every $d \in \mathbb{N}$ and every
slope $\alpha \in [0, 1]$, the closed shift-invariant subshift
`Dynamics.sturmianCubeSubshift d α` of $([0, 1]^d)^{\mathbb{Z}}$ satisfies
$\mathrm{mdim}(\mathbb{Z} \curvearrowright Y_{d, \alpha}) = d \alpha$. -/
theorem meanDim_sturmianCubeSubshift (d : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    @meanDim (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift d α) _ _
      (sturmianCubeAction d α) = ENNReal.ofReal ((d : ℝ) * α) :=
  le_antisymm (meanDim_sturmianCubeSubshift_le d h0 h1) (meanDim_sturmianCubeSubshift_ge d h0 h1)

/-- **Existence of subshifts with prescribed mean dimension**: for every real $\rho \ge 0$ and
every $d \in \mathbb{N}$ with $\rho \le d$, there exists a closed shift-invariant subshift
$Y \subseteq (\mathrm{Multiplicative}\,\mathbb{Z} \to \mathrm{Fin}\,d \to [0, 1])$ whose mean
topological dimension equals $\mathrm{ENNReal.ofReal}\,\rho$. -/
theorem exists_subshift_meanDim_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) {d : ℕ} (hρd : ρ ≤ (d : ℝ)) :
    ∃ (Y : Set (Multiplicative ℤ → Fin d → I)),
      IsClosed Y ∧
      (∀ g : Multiplicative ℤ, ∀ y ∈ Y,
        @HSMul.hSMul (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I)
          (Multiplicative ℤ → Fin d → I)
          (@instHSMul (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I)
            (Dynamics.shiftMulAction (Multiplicative ℤ) (Fin d → I)).toSMul) g y ∈ Y) ∧
      ∃ inst : MulAction (Multiplicative ℤ) Y,
        (∀ g (y : Y), (inst.smul g y).val =
          @HSMul.hSMul (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I)
            (Multiplicative ℤ → Fin d → I)
            (@instHSMul (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I)
              (Dynamics.shiftMulAction (Multiplicative ℤ) (Fin d → I)).toSMul) g y.val) ∧
        @meanDim (Multiplicative ℤ) Y _ _ inst = ENNReal.ofReal ρ := by
  let _ : MulAction (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I) :=
    Dynamics.shiftMulAction (Multiplicative ℤ) (Fin d → I)
  by_cases hd0 : d = 0
  · subst hd0; have hρ_eq : ρ = 0 := le_antisymm (by simpa using hρd) hρ0; subst hρ_eq
    exact ⟨Dynamics.sturmianCubeSubshift 0 0, Dynamics.isClosed_sturmianCubeSubshift 0 0,
      fun g _ hy ↦ Dynamics.smul_mem_sturmianCubeSubshift 0 0 g hy,
      sturmianCubeAction 0 0, fun _ _ ↦ rfl, by
        simpa using meanDim_sturmianCubeSubshift 0 le_rfl zero_le_one⟩
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    refine ⟨Dynamics.sturmianCubeSubshift d (ρ / d),
      Dynamics.isClosed_sturmianCubeSubshift d (ρ / d),
      fun g _ hy ↦ Dynamics.smul_mem_sturmianCubeSubshift d (ρ / d) g hy,
      sturmianCubeAction d (ρ / d), fun _ _ ↦ rfl, ?_⟩
    rw [meanDim_sturmianCubeSubshift d (div_nonneg hρ0 hd_pos.le) ((div_le_one hd_pos).mpr hρd)]
    congr 1; exact mul_div_cancel₀ ρ hd_pos.ne'

-- Non-degenerate witness: `Y_{2, 1/2}` is nontrivial and has mean dimension `1`.
example :
    ∃ x ∈ Dynamics.sturmianCubeSubshift 2 (1 / 2),
      x ≠ 0 ∧
        @meanDim (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift 2 (1 / 2)) _ _
          (sturmianCubeAction 2 (1 / 2)) = 1 := by
  let x : Multiplicative ℤ → Fin 2 → I :=
    fun n _ ↦ if Dynamics.beattySeq (1 / 2) n = true then 1 else 0
  have hx_mem : x ∈ Dynamics.sturmianCubeSubshift 2 (1 / 2) :=
    ⟨Dynamics.beattySeq (1 / 2), Dynamics.beattySeq_mem_beattyHull (1 / 2),
      fun n hn ↦ funext fun _ ↦ by dsimp only [x]; rw [hn]; rfl⟩
  have h1_true : Dynamics.beattySeq (1 / 2) (Multiplicative.ofAdd 1) = true := by
    simp only [Dynamics.beattySeq_apply, toAdd_ofAdd, decide_eq_true_eq]
    norm_num
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_fun h0 (Multiplicative.ofAdd 1)) 0
    simp only [x, h1_true, ↓reduceIte, Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hmdim :
      @meanDim (Multiplicative ℤ) (Dynamics.sturmianCubeSubshift 2 (1 / 2)) _ _
        (sturmianCubeAction 2 (1 / 2)) = 1 := by
    rw [meanDim_sturmianCubeSubshift 2 (by norm_num) (by norm_num)]
    norm_num
  exact ⟨x, hx_mem, hx_ne, hmdim⟩

end PrescribedMeanDimension

end MulAction
