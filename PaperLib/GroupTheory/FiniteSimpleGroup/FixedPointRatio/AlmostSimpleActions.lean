module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Projective
public import PaperLib.Meta.Megatheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Almost Simple Doubly Transitive Permutation Actions and Fixed-Point-Ratio Bounds

This module develops the action-level Cameron–Praeger classification corollaries for finite almost
simple $2$-transitive permutation groups and the Liebeck–Saxl fixed-point-ratio megatheorem for
the unitary, Suzuki, and small Ree $2$-transitive families, together with proved projective-space
and degree-$> 276$ fixed-point-ratio consequences and unmarked (under standard Lean axioms)
base-case, sharpness, and concrete projective witness theorems:

1. **Action-level Cameron–Praeger corollaries**: deduced from the unified action-level
   Cameron–Praeger megatheorem `PaperLib.MulAction.cameronPraeger_doublyTransitiveAction` in
   `PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive`:
   - `PaperLib.MulAction.cameronPraeger_almostSimpleTwoTransitiveAction`
     (`@[megatheorem_corollary]`): every finite faithful almost simple $2$-transitive group action
     $(G, \Omega)$ in `PaperLib.MulAction.IsAlmostSimpleTwoTransitive` satisfies the explicit
     action-level family decomposition `MulAction.IsAlmostSimpleTwoTransitiveAction`.
   - `PaperLib.MulAction.xor_isAffine_isAlmostSimpleTwoTransitiveAction`.
2. **Liebeck–Saxl bound for $\mathrm{PSU}_3(q)$, $\mathrm{Sz}(q)$, ${}^2 G_2(q)$**:
   `PaperLib.MulAction.liebeckSaxl_unitary_suzuki_ree_fpr` states that every nonidentity element
   $x \in G$ in a finite faithful almost simple $2$-transitive action with socle $\mathrm{PSU}_3(q)$
   on $q^3 + 1$ points ($q \ge 3$), $\mathrm{Sz}(q)$ on $q^2 + 1$ points ($q = 2^{2m+1}$,
   $m \ge 1$), or ${}^2 G_2(q)$ on $q^3 + 1$ points ($q = 3^{2m+1}$, $m \ge 1$) satisfies
   $\mathrm{fpr}(x) \le 4 / (3 q)$.
3. **Unmarked projective bound (standard Lean axioms)**:
   `PaperLib.Matrix.ProjectiveGammaLinearGroup.projective_fpr_le_four_div_three_mul_of_three_le`
   proves that for $d \ge 3$ and $|K| > 4$, every nonidentity $g \in \mathrm{P\Gamma L}_d(K)$
   satisfies $\mathrm{fpr}_{\mathbb{P}_K(K^d)}(g) \le 4 / (3 |K|)$.
4. **Degree-$> 276$ Liebeck–Saxl classification (`@[megatheorem_corollary]`)**:
   - `PaperLib.MulAction.liebeckSaxl_almostSimpleTwoTransitiveAction_gt_276`: any finite faithful
     almost simple $2$-transitive action $(G, \Omega)$ with $|\Omega| > 276$ and
     $\mathrm{Alt}(\Omega) \not\le \mathrm{im}(G)$ falls into small-field projective ($q \le 4$),
     symplectic $\mathrm{Sp}_{2m}(2)$ ($m \ge 3$), bounded ratio $\mathrm{fpr}(x) \le 4 / (3 q)$
     ($q \ge 5$), or $\mathrm{PSL}_2(q)$ ($q > 4$) on $q + 1$ points where elements with
     $\mathrm{fpr}(x) > 4 / (3 q)$ fix $2$ or $q_0 + 1$ points ($q = q_0^r$, $r \ge 2$).
   - `PaperLib.MulAction.almostSimpleTwoTransitiveAction_fpr_ne_one_third_of_gt_276_of_not_sp`:
     excludes $\mathrm{fpr}(x) = 1 / 3$ whenever $|\Omega| > 276$ and $(G, \Omega)$ is neither
     alternating nor $\mathrm{Sp}_{2m}(2)$ on $\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon(2m, 2)$.
5. **Unmarked base-case and sharpness theorems (standard Lean axioms)**:
   - `PaperLib.MulAction.cameronPraeger_action_baseCase_alternating_finFive`:
     `(alternatingGroup (Fin 5), Fin 5)` satisfies both `IsAlmostSimpleTwoTransitive` and
     `IsAlmostSimpleTwoTransitiveAction`.
   - `PaperLib.MulAction.cameronPraeger_action_sharpness_zmod_four`:
     `Subgroup.zpowers (Equiv.addLeft (1 : ZMod 4))` on `ZMod 4` is faithful and $1$-transitive
     on $4$ points, not $2$-transitive, and satisfies neither `IsAlmostSimpleTwoTransitiveAction`
     nor `Group.IsAlmostSimple`.

## Main declarations

- `PaperLib.MulAction.liebeckSaxl_unitary_suzuki_ree_fpr` (`megatheorem`).
- `PaperLib.MulAction.cameronPraeger_almostSimpleTwoTransitiveAction` (`@[megatheorem_corollary]`),
  `PaperLib.MulAction.xor_isAffine_isAlmostSimpleTwoTransitiveAction`,
  `PaperLib.MulAction.liebeckSaxl_almostSimpleTwoTransitiveAction_gt_276`,
  `PaperLib.MulAction.almostSimpleTwoTransitiveAction_fpr_ne_one_third_of_gt_276_of_not_sp`.
- `PaperLib.Matrix.ProjectiveGammaLinearGroup.projective_fpr_le_four_div_three_mul_of_three_le`,
  `PaperLib.MulAction.cameronPraeger_action_baseCase_alternating_finFive`,
  `PaperLib.MulAction.cameronPraeger_action_sharpness_zmod_four`.

## References

- P. J. Cameron, *Finite permutation groups and finite simple groups*, Bull. London Math. Soc.
  **13** (1981), no. 1, 1–22, §5, DOI: `10.1112/blms/13.1.1`.
- P. J. Cameron, *Permutation Groups*, LMS Student Texts 45, Cambridge University Press (1999),
  Table 7.4 (pp. 196–198), DOI: `10.1017/CBO9780511623677`.
- M. W. Liebeck and J. Saxl, *Minimal degrees of primitive permutation groups, with an application
  to monodromy groups of covers of Riemann surfaces*, Proc. London Math. Soc. (3) **63** (1991),
  no. 2, 266–314, Theorem 1, DOI: `10.1112/plms/s3-63.2.266`.
* Benjamin Marsh, *Cyclic Shuffle Groups: Universal Two-Transitivity and Complete
  Classification*, arXiv:2608.12526 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Section 1: Unmarked projective and permutation-isomorphism helpers -/

namespace PaperLib.Matrix.ProjectiveGammaLinearGroup

open _root_.Matrix _root_.Matrix.ProjectiveGammaLinearGroup

private lemma three_mul_fixed_lt_four_card_div_three_aux {q₀ d r : ℕ} (hq₀ : 2 ≤ q₀)
    (hd : 3 ≤ d) (hr : 2 ≤ r) (hq4 : 4 < q₀ ^ r) :
    3 * q₀ ^ r * (q₀ ^ d - 1) * (q₀ ^ r - 1) < 4 * (q₀ - 1) * (q₀ ^ (r * d) - 1) := by
  have hq₀1 : 1 ≤ q₀ := by omega
  have hqr : 1 ≤ q₀ ^ r := Nat.one_le_pow r q₀ hq₀1
  have hqd : 1 ≤ q₀ ^ d := Nat.one_le_pow d q₀ hq₀1
  have hqrd : 1 ≤ q₀ ^ (r * d) := Nat.one_le_pow (r * d) q₀ hq₀1
  by_cases hdr : d = 3 ∧ r = 2
  · obtain ⟨rfl, rfl⟩ := hdr
    have hq₀3 : 3 ≤ q₀ := by
      by_contra hlt
      have hq2 : q₀ = 2 := by omega
      subst hq2
      omega
    zify [hq₀1, hqr, hqd, hqrd]
    have hpos3 : (0 : ℤ) < (q₀ : ℤ) ^ 3 - 1 := by nlinarith
    have hineq : 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 - 1) <
        4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 3 + 1) := by
      have hfac2 : (q₀ : ℤ) ^ 2 - 1 = ((q₀ : ℤ) - 1) * ((q₀ : ℤ) + 1) := by ring
      have hpos1 : (0 : ℤ) < (q₀ : ℤ) - 1 := by omega
      have hcub : 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) + 1) < 4 * ((q₀ : ℤ) ^ 3 + 1) := by nlinarith
      calc 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 - 1)
        _ = ((q₀ : ℤ) - 1) * (3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) + 1)) := by rw [hfac2]; ring
        _ < ((q₀ : ℤ) - 1) * (4 * ((q₀ : ℤ) ^ 3 + 1)) := mul_lt_mul_of_pos_left hcub hpos1
        _ = 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 3 + 1) := by ring
    have hmul : 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 - 1) * ((q₀ : ℤ) ^ 3 - 1) <
        4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 3 + 1) * ((q₀ : ℤ) ^ 3 - 1) :=
      mul_lt_mul_of_pos_right hineq hpos3
    have hfac : ((q₀ : ℤ) ^ 3 + 1) * ((q₀ : ℤ) ^ 3 - 1) = (q₀ : ℤ) ^ (2 * 3) - 1 := by ring
    calc 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) ^ 3 - 1) * ((q₀ : ℤ) ^ 2 - 1)
      _ = 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 - 1) * ((q₀ : ℤ) ^ 3 - 1) := by ring
      _ < 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 3 + 1) * ((q₀ : ℤ) ^ 3 - 1) := hmul
      _ = 4 * ((q₀ : ℤ) - 1) * (((q₀ : ℤ) ^ 3 + 1) * ((q₀ : ℤ) ^ 3 - 1)) := by ring
      _ = 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ (2 * 3) - 1) := by rw [hfac]
  · by_cases hdr3 : (d = 3 ∧ r = 3) ∨ (d = 3 ∧ r = 4) ∨ (d ≥ 4 ∧ r = 2)
    · rcases hdr3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hd4, rfl⟩
      · have hq3_pos : 1 ≤ q₀ ^ 3 := hqd
        have hq9_pos : 1 ≤ q₀ ^ 9 := hqrd
        zify [hq₀1, hq3_pos, hq9_pos]
        have hpos3 : (0 : ℤ) < (q₀ : ℤ) ^ 3 - 1 := by nlinarith
        have hfac : (q₀ : ℤ) ^ 9 - 1 = ((q₀ : ℤ) ^ 3 - 1) * ((q₀ : ℤ) ^ 6 + (q₀ : ℤ) ^ 3 + 1) := by
          ring
        have hineq : 3 * (q₀ : ℤ) ^ 3 * ((q₀ : ℤ) ^ 3 - 1) <
            4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 6 + (q₀ : ℤ) ^ 3 + 1) := by
          nlinarith
        have hmul := mul_lt_mul_of_pos_right hineq hpos3
        calc 3 * (q₀ : ℤ) ^ 3 * ((q₀ : ℤ) ^ 3 - 1) * ((q₀ : ℤ) ^ 3 - 1)
          _ < 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 6 + (q₀ : ℤ) ^ 3 + 1) * ((q₀ : ℤ) ^ 3 - 1) := hmul
          _ = 4 * ((q₀ : ℤ) - 1) *
              (((q₀ : ℤ) ^ 3 - 1) * ((q₀ : ℤ) ^ 6 + (q₀ : ℤ) ^ 3 + 1)) := by ring
          _ = 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ (3 * 3) - 1) := by rw [← hfac]
      · have hq4_pos : 1 ≤ q₀ ^ 4 := hqr
        have hq12_pos : 1 ≤ q₀ ^ 12 := hqrd
        have hpos3_nat : 0 < q₀ ^ 3 - 1 := by
          have : 8 ≤ q₀ ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left hq₀ 3)
          omega
        zify [hq₀1, hq4_pos, hqd, hq12_pos]
        have hpos3 : (0 : ℤ) < (q₀ : ℤ) ^ 3 - 1 := by exact_mod_cast hpos3_nat
        have hfac :
            (q₀ : ℤ) ^ 12 - 1 =
              ((q₀ : ℤ) ^ 3 - 1) *
                ((q₀ : ℤ) ^ 9 + (q₀ : ℤ) ^ 6 + (q₀ : ℤ) ^ 3 + 1) := by ring
        have hineq : 3 * (q₀ : ℤ) ^ 4 * ((q₀ : ℤ) ^ 4 - 1) <
            4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 9 + (q₀ : ℤ) ^ 6 + (q₀ : ℤ) ^ 3 + 1) := by
          set t : ℤ := (q₀ : ℤ) - 2
          have ht : 0 ≤ t := by
            have : (2 : ℤ) ≤ (q₀ : ℤ) := by exact_mod_cast hq₀
            omega
          have hqeq : (q₀ : ℤ) = t + 2 := by ring
          rw [hqeq]
          have hdiff :
              4 * (t + 2 - 1) * ((t + 2) ^ 9 + (t + 2) ^ 6 + (t + 2) ^ 3 + 1) -
                3 * (t + 2) ^ 4 * ((t + 2) ^ 4 - 1) =
              1620 + 9396 * t + 24144 * t ^ 2 + 36212 * t ^ 3 + 35159 * t ^ 4 +
                23136 * t ^ 5 + 10468 * t ^ 6 + 3220 * t ^ 7 + 645 * t ^ 8 +
                76 * t ^ 9 + 4 * t ^ 10 := by ring
          have hpos_rhs : (0 : ℤ) <
              1620 + 9396 * t + 24144 * t ^ 2 + 36212 * t ^ 3 + 35159 * t ^ 4 +
                23136 * t ^ 5 + 10468 * t ^ 6 + 3220 * t ^ 7 + 645 * t ^ 8 +
                76 * t ^ 9 + 4 * t ^ 10 := by positivity
          linarith
        have hmul := mul_lt_mul_of_pos_right hineq hpos3
        calc 3 * (q₀ : ℤ) ^ 4 * ((q₀ : ℤ) ^ 3 - 1) * ((q₀ : ℤ) ^ 4 - 1)
          _ = 3 * (q₀ : ℤ) ^ 4 * ((q₀ : ℤ) ^ 4 - 1) * ((q₀ : ℤ) ^ 3 - 1) := by ring
          _ < 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 9 + (q₀ : ℤ) ^ 6 + (q₀ : ℤ) ^ 3 + 1) *
              ((q₀ : ℤ) ^ 3 - 1) := hmul
          _ = 4 * ((q₀ : ℤ) - 1) *
              (((q₀ : ℤ) ^ 3 - 1) *
                ((q₀ : ℤ) ^ 9 + (q₀ : ℤ) ^ 6 + (q₀ : ℤ) ^ 3 + 1)) := by ring
          _ = 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ (4 * 3) - 1) := by rw [← hfac]
      · have hq2_pos : 1 ≤ q₀ ^ 2 := hqr
        have hq2d_pos : 1 ≤ q₀ ^ (2 * d) := hqrd
        have h3q : q₀ ^ 2 ≤ q₀ ^ d := Nat.pow_le_pow_right hq₀1 (by omega)
        have h4q : q₀ ^ 4 ≤ q₀ ^ d := Nat.pow_le_pow_right hq₀1 hd4
        have hpos_d : 1 ≤ q₀ ^ d - 1 := by omega
        zify [hq₀1, hq2_pos, hqd, hq2d_pos]
        have hposd : (0 : ℤ) < (q₀ : ℤ) ^ d - 1 := by exact_mod_cast hpos_d
        have hfac2 : (q₀ : ℤ) ^ (2 * d) - 1 = ((q₀ : ℤ) ^ d - 1) * ((q₀ : ℤ) ^ d + 1) := by ring
        have hq₀3 : 3 ≤ q₀ := by
          by_contra hlt
          have hq2 : q₀ = 2 := by omega
          subst hq2
          omega
        have h4_le_d : (16 : ℤ) ≤ (q₀ : ℤ) ^ d := by
          have : (2 : ℤ) ^ 4 ≤ (q₀ : ℤ) ^ 4 := by
            exact_mod_cast Nat.pow_le_pow_left hq₀ 4
          have h4d : (q₀ : ℤ) ^ 4 ≤ (q₀ : ℤ) ^ d := by exact_mod_cast h4q
          linarith
        have hcub : 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 - 1) <
            4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ d + 1) := by
          have h1 : (q₀ : ℤ) ^ 2 - 1 = ((q₀ : ℤ) - 1) * ((q₀ : ℤ) + 1) := by ring
          have hpos1 : (0 : ℤ) < (q₀ : ℤ) - 1 := by omega
          have hstep : 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) + 1) < 4 * ((q₀ : ℤ) ^ d + 1) := by
            have hq2_le : (q₀ : ℤ) ^ 4 ≤ (q₀ : ℤ) ^ d := by exact_mod_cast h4q
            nlinarith
          calc 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 - 1)
            _ = ((q₀ : ℤ) - 1) * (3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) + 1)) := by rw [h1]; ring
            _ < ((q₀ : ℤ) - 1) * (4 * ((q₀ : ℤ) ^ d + 1)) := mul_lt_mul_of_pos_left hstep hpos1
            _ = 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ d + 1) := by ring
        have hmul := mul_lt_mul_of_pos_right hcub hposd
        calc 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) ^ d - 1) * ((q₀ : ℤ) ^ 2 - 1)
          _ = 3 * (q₀ : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 - 1) * ((q₀ : ℤ) ^ d - 1) := by ring
          _ < 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ d + 1) * ((q₀ : ℤ) ^ d - 1) := hmul
          _ = 4 * ((q₀ : ℤ) - 1) * (((q₀ : ℤ) ^ d - 1) * ((q₀ : ℤ) ^ d + 1)) := by ring
          _ = 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ (2 * d) - 1) := by rw [← hfac2]
    · have h1 : 3 * q₀ ^ r * (q₀ ^ d - 1) * (q₀ ^ r - 1) < 3 * q₀ ^ (2 * r + d) := by
        have h2r_eq : q₀ ^ (2 * r + d) = q₀ ^ r * q₀ ^ d * q₀ ^ r := by
          rw [two_mul, add_assoc, pow_add, pow_add]
          ring
        rw [h2r_eq]
        have hmul_lt : (q₀ ^ d - 1) * (q₀ ^ r - 1) < q₀ ^ d * q₀ ^ r :=
          Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
        have hpos3 : 0 < 3 * q₀ ^ r := by omega
        calc 3 * q₀ ^ r * (q₀ ^ d - 1) * (q₀ ^ r - 1)
          _ = 3 * q₀ ^ r * ((q₀ ^ d - 1) * (q₀ ^ r - 1)) := Nat.mul_assoc _ _ _
          _ < 3 * q₀ ^ r * (q₀ ^ d * q₀ ^ r) := Nat.mul_lt_mul_of_pos_left hmul_lt hpos3
          _ = 3 * (q₀ ^ r * q₀ ^ d * q₀ ^ r) := by ring
      have hexp : 2 * r + d + 2 ≤ r * d := by
        by_cases hd3 : d = 3
        · subst hd3
          have hr5 : 5 ≤ r := by
            by_contra hlt
            have hr234 : (3 = 3 ∧ r = 2) ∨ (3 = 3 ∧ r = 3) ∨ (3 = 3 ∧ r = 4) := by omega
            rcases hr234 with h2 | h3 | h4
            · exact hdr h2
            · exact hdr3 (Or.inl h3)
            · exact hdr3 (Or.inr (Or.inl h4))
          omega
        · have hd4 : 4 ≤ d := by omega
          have hr3 : 3 ≤ r := by
            by_contra hlt
            have hr2 : r = 2 := by omega
            exact hdr3 (Or.inr (Or.inr ⟨hd4, hr2⟩))
          have h2d : 3 * d ≤ r * d := Nat.mul_le_mul_right d hr3
          have h4r : r * 4 ≤ r * d := Nat.mul_le_mul_left r hd4
          omega
      have h4pow : 4 * q₀ ^ (2 * r + d) ≤ q₀ ^ (r * d) := by
        calc 4 * q₀ ^ (2 * r + d)
          _ ≤ q₀ ^ 2 * q₀ ^ (2 * r + d) := Nat.mul_le_mul_right _ (by nlinarith)
          _ = q₀ ^ (2 * r + d + 2) := by rw [← pow_add, add_comm 2]
          _ ≤ q₀ ^ (r * d) := Nat.pow_le_pow_right hq₀1 hexp
      have h4_le_pow : 4 ≤ q₀ ^ (2 * r + d) := by
        have : 2 ^ 2 ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq₀ 2
        have : q₀ ^ 2 ≤ q₀ ^ (2 * r + d) := Nat.pow_le_pow_right hq₀1 (by omega)
        omega
      have h_le_prod : 4 * (q₀ ^ (r * d) - 1) ≤ 4 * (q₀ - 1) * (q₀ ^ (r * d) - 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (by omega))
      calc 3 * q₀ ^ r * (q₀ ^ d - 1) * (q₀ ^ r - 1)
        _ < 3 * q₀ ^ (2 * r + d) := h1
        _ ≤ 4 * q₀ ^ (2 * r + d) - 4 := by omega
        _ ≤ 4 * (q₀ ^ (r * d) - 1) := by omega
        _ ≤ 4 * (q₀ - 1) * (q₀ ^ (r * d) - 1) := h_le_prod

/-- **Projective $4/(3q)$ fixed-point-ratio bound ($d \ge 3$, $|K| > 4$)**: over a finite field
$K$ with $|K| > 4$ and dimension $d \ge 3$, every nonidentity element
$g \in \mathrm{P\Gamma L}_d(K)$ satisfies $\mathrm{fpr}_{\mathbb{P}_K(K^d)}(g) \le 4 / (3 |K|)$
(proved strictly under standard Lean axioms). -/
theorem projective_fpr_le_four_div_three_mul_of_three_le {d : ℕ} {K : Type*} [Field K]
    [Finite K] (hd : 3 ≤ d) (hq : 4 < Nat.card K) {g : ProjectiveGammaLinearGroup d K}
    (hg : g ≠ 1) :
    PaperLib.MulAction.fixedPointRatio (ProjectiveGammaLinearGroup d K)
      (Projectivization K (Fin d → K)) g ≤ 4 / (3 * (Nat.card K : ℝ)) := by
  rw [PaperLib.MulAction.fixedPointRatio_def]
  set q := Nat.card K
  set N := Nat.card (Projectivization K (Fin d → K))
  set F := Nat.card (MulAction.fixedBy (Projectivization K (Fin d → K)) g)
  have hN_mul : N * (q - 1) = q ^ d - 1 := Projectivization.natCard_fin_mul_sub_one K d
  have hqd_ge : 5 ≤ q ^ d := by
    calc 5 ≤ q ^ 1 := by simpa
      _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  have hN_pos : 0 < N := by
    by_contra h0
    simp only [not_lt, Nat.le_zero] at h0
    rw [h0, zero_mul] at hN_mul
    omega
  suffices 3 * q * F ≤ 4 * N by
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h3qR : (0 : ℝ) < 3 * (q : ℝ) := by
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    rw [div_le_div_iff₀ hNR h3qR]
    exact_mod_cast (by nlinarith : F * (3 * q) ≤ 4 * N)
  rcases fixedBy_dichotomy (by omega) hg with hlin | ⟨q₀, r, hq₀, hr, hq_eq, hF_mul, _⟩
  · suffices 3 * q * F * (q - 1) ≤ 4 * N * (q - 1) from
      le_of_mul_le_mul_right this (by omega : 0 < q - 1)
    change F * (q - 1) ≤ (q ^ (d - 1) - 1) + (q - 1) at hlin
    rw [mul_assoc (4 : ℕ) N (q - 1), hN_mul, Nat.mul_assoc]
    have h3q : 3 * q * (F * (q - 1)) ≤ 3 * q * ((q ^ (d - 1) - 1) + (q - 1)) :=
      Nat.mul_le_mul_left (3 * q) hlin
    have hqd_split : q ^ d = q * q ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hq2_le : q ^ 2 ≤ q ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    set A := q ^ (d - 1)
    have hA_ge : q ^ 2 ≤ A := hq2_le
    have h1q : 1 ≤ q := by omega
    have h1A : 1 ≤ A := by nlinarith
    have hqd_ge1 : 1 ≤ q * A := by nlinarith
    rw [hqd_split]
    zify [h1q, h1A, hqd_ge1] at h3q ⊢
    have hsq : (q : ℤ) ^ 2 ≤ (A : ℤ) := by exact_mod_cast hA_ge
    have hineq :
        3 * (q : ℤ) * ((A : ℤ) - 1 + ((q : ℤ) - 1)) ≤ 4 * ((q : ℤ) * (A : ℤ) - 1) := by
      nlinarith
    linarith
  · suffices 3 * q * F * ((q₀ - 1) * (q₀ ^ r - 1)) < 4 * N * ((q₀ - 1) * (q₀ ^ r - 1)) by
      exact le_of_lt (lt_of_mul_lt_mul_right this (Nat.zero_le _))
    have hlhs : 3 * q * F * ((q₀ - 1) * (q₀ ^ r - 1)) =
        3 * q₀ ^ r * (q₀ ^ d - 1) * (q₀ ^ r - 1) := by
      calc 3 * q * F * ((q₀ - 1) * (q₀ ^ r - 1))
        _ = 3 * q * (F * (q₀ - 1)) * (q₀ ^ r - 1) := by ring
        _ = 3 * q₀ ^ r * (q₀ ^ d - 1) * (q₀ ^ r - 1) := by
          dsimp only [F, q]
          rw [hF_mul, hq_eq]
    have hrhs_mul : N * (q₀ ^ r - 1) = q₀ ^ (r * d) - 1 := by
      calc N * (q₀ ^ r - 1)
        _ = N * (q - 1) := by dsimp only [q]; rw [hq_eq]
        _ = q ^ d - 1 := hN_mul
        _ = q₀ ^ (r * d) - 1 := by dsimp only [q]; rw [← hq_eq, ← pow_mul]
    have hrhs_eq : 4 * N * ((q₀ - 1) * (q₀ ^ r - 1)) = 4 * (q₀ - 1) * (q₀ ^ (r * d) - 1) := by
      calc 4 * N * ((q₀ - 1) * (q₀ ^ r - 1))
        _ = 4 * (q₀ - 1) * (N * (q₀ ^ r - 1)) := by ring
        _ = 4 * (q₀ - 1) * (q₀ ^ (r * d) - 1) := by rw [hrhs_mul]
    rw [hlhs, hrhs_eq]
    exact three_mul_fixed_lt_four_card_div_three_aux hq₀ hd hr (hq_eq.symm ▸ hq)

end PaperLib.Matrix.ProjectiveGammaLinearGroup

namespace PaperLib.MulAction

open _root_.MulAction

private lemma fixedPointRatio_ne_one_third_of_isPermActionEquiv {G₁ Ω₁ G₂ Ω₂ : Type*} [Group G₁]
    [MulAction G₁ Ω₁] [Group G₂] [MulAction G₂ Ω₂] (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂)
    (h₂ : ∀ y : G₂, fixedPointRatio G₂ Ω₂ y ≠ 1 / 3) (x : G₁) :
    fixedPointRatio G₁ Ω₁ x ≠ 1 / 3 := by
  obtain ⟨φ, hφ⟩ := h.fixedPointRatio_eq
  rw [hφ x]
  exact h₂ (φ x)

private lemma fixedPointRatio_ne_one_third_of_subgroup {G₂ Ω₂ : Type*} [Group G₂]
    [MulAction G₂ Ω₂] (K : Subgroup G₂)
    (h₂ : ∀ y : G₂, fixedPointRatio G₂ Ω₂ y ≠ 1 / 3) (k : K) :
    fixedPointRatio K Ω₂ k ≠ 1 / 3 := by
  have heq : fixedPointRatio K Ω₂ k = fixedPointRatio G₂ Ω₂ k.val := by
    rw [fixedPointRatio_def, fixedPointRatio_def]
    rfl
  rw [heq]
  exact h₂ k.val

/-! ### Section 2: Liebeck–Saxl megatheorem for unitary, Suzuki, and small Ree actions -/

section ActionMegatheorems

universe u v

/-- **Liebeck–Saxl Fixed-Point-Ratio Bound for Unitary, Suzuki, and Small Ree $2$-Transitive
Actions**: for any finite faithful almost simple $2$-transitive permutation group $(G, \Omega)$
whose socle–degree pair is $(\mathrm{PSU}_3(q), q^3 + 1)$ ($q \ge 3$), $(\mathrm{Sz}(q), q^2 + 1)$
($q = 2^{2m+1}$, $m \ge 1$), or $({}^2 G_2(q), q^3 + 1)$ ($q = 3^{2m+1}$, $m \ge 1$), every
nonidentity element $x \in G$ satisfies $\mathrm{fpr}(x) \le 4 / (3 q)$.

Reference: M. W. Liebeck and J. Saxl, *Minimal degrees of primitive permutation groups, with an
application to monodromy groups of covers of Riemann surfaces*, Proc. London Math. Soc. (3) **63**
(1991), no. 2, 266–314, Theorem 1. -/
megatheorem liebeckSaxl_unitary_suzuki_ree_fpr {G : Type u} {Ω : Type v} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω] (has : Group.IsAlmostSimple G)
    (h2 : IsMultiplyPretransitive G Ω 2) {q : ℕ}
    (hLie :
      (∃ (qp : TauCeti.PrimePower) (hq : 3 ≤ qp.card), q = qp.card ∧
          Nat.card Ω = q ^ 3 + 1 ∧
          Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.psuThree qp hq).Group)) ∨
        (∃ (m : ℕ) (hm : 1 ≤ m), q = 2 ^ (2 * m + 1) ∧ Nat.card Ω = q ^ 2 + 1 ∧
          Nonempty (Subgroup.socle G ≃*
            (PaperLib.ValidLieTypeIndex.suzukiOfPos m hm).Group)) ∨
        (∃ (m : ℕ) (hm : 1 ≤ m), q = 3 ^ (2 * m + 1) ∧ Nat.card Ω = q ^ 3 + 1 ∧
          Nonempty (Subgroup.socle G ≃*
            (PaperLib.ValidLieTypeIndex.reeG2OfPos m hm).Group)))
    {x : G} (hx : x ≠ 1) :
    PaperLib.MulAction.fixedPointRatio G Ω x ≤ 4 / (3 * (q : ℝ))

end ActionMegatheorems

/-! ### Section 3: `@[megatheorem_corollary]` classification and degree-$> 276$ corollaries -/

section Corollaries

universe u v

/-- **Action-level Cameron–Praeger Classification of Almost Simple $2$-Transitive Groups**:
every finite faithful almost simple $2$-transitive permutation action $(G, \Omega)$ satisfying
`PaperLib.MulAction.IsAlmostSimpleTwoTransitive` belongs to one of the ten explicit action families
of `MulAction.IsAlmostSimpleTwoTransitiveAction`: alternating/symmetric on $\Omega$,
$\mathrm{Alt}(7)$ of degree $15$, projective $\mathrm{PSL}_d(q) \le K \le \mathrm{P\Gamma L}_d(q)$
on $\mathbb{P}_{\mathbb{F}_q}(\mathbb{F}_q^d)$, $\mathrm{PSL}_2(11)$ of degree $11$,
$\mathrm{P\Gamma L}_2(8)$ of degree $28$, $\mathrm{Sp}_{2m}(2)$ on
$\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon(2m, 2)$ ($m \ge 3$), $\mathrm{PSU}_3(q)$ ($q \ge 3$),
$\mathrm{Sz}(2^{2m+1})$ ($m \ge 1$), ${}^2 G_2(3^{2m+1})$ ($m \ge 1$), or one of the eight sporadic
actions ($M_{11}$ of degrees $11, 12$, $M_{12}$, $M_{22}$, $M_{23}$, $M_{24}$, $\mathrm{HS}$,
$\mathrm{Co}_3$).

Proved as a corollary of `PaperLib.MulAction.cameronPraeger_doublyTransitiveAction`. -/
@[megatheorem_corollary]
theorem cameronPraeger_almostSimpleTwoTransitiveAction {G : Type u} {Ω : Type v} [Group G]
    [MulAction G Ω] (hAS : PaperLib.MulAction.IsAlmostSimpleTwoTransitive G Ω) :
    IsAlmostSimpleTwoTransitiveAction G Ω := by
  have : Finite Ω := hAS.1
  have : FaithfulSMul G Ω := hAS.2.1
  have : Finite G := Finite.of_injective (toPermHom G Ω) fun _ _ h ↦ toPerm_injective h
  have h5 : 5 ≤ Nat.card Ω :=
    PaperLib.MulAction.five_le_of_isAlmostSimpleTwoTransitivePair hAS.2.2.2.2.1
  exact (PaperLib.MulAction.cameronPraeger_doublyTransitiveAction (by omega)
    hAS.2.2.1).resolve_left
    (PaperLib.MulAction.not_isAffineTwoTransitive_of_isAlmostSimpleTwoTransitive hAS)

/-- **Exclusive-or action-level Cameron–Praeger dichotomy**: every finite faithful $2$-transitive
permutation group of degree at least $2$ is *exclusively* either affine $2$-transitive or an action
in `MulAction.IsAlmostSimpleTwoTransitiveAction`. -/
@[megatheorem_corollary]
theorem xor_isAffine_isAlmostSimpleTwoTransitiveAction {G : Type*} {Ω : Type*} [Group G]
    [Finite G] [MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω] (hΩ : 2 ≤ Nat.card Ω)
    (h2 : IsMultiplyPretransitive G Ω 2) :
    Xor (PaperLib.MulAction.IsAffineTwoTransitive G Ω) (IsAlmostSimpleTwoTransitiveAction G Ω) :=
  (PaperLib.MulAction.cameronPraeger_doublyTransitiveAction hΩ h2).elim
    (fun hAff ↦ Or.inl ⟨hAff, not_isAlmostSimpleTwoTransitiveAction_of_isAffineTwoTransitive hAff⟩)
    (fun hAS ↦ Or.inr ⟨hAS, not_isAffineTwoTransitive_of_isAlmostSimpleTwoTransitiveAction hAS⟩)

private lemma natCard_psuThree_gt_276_bounds {q : ℕ} (hq : 3 ≤ q) (hdeg : 276 < q ^ 3 + 1) :
    7 ≤ q := by
  by_contra hlt
  have hle : q ≤ 6 := by omega
  have hpow : q ^ 3 ≤ 6 ^ 3 := Nat.pow_le_pow_left hle 3
  omega

private lemma natCard_suzuki_gt_276 {m : ℕ} (hm : 1 ≤ m)
    (hdeg : 276 < (2 ^ (2 * m + 1)) ^ 2 + 1) : 2 ≤ m ∧ 32 ≤ 2 ^ (2 * m + 1) := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    norm_num at hdeg
  refine ⟨hm2, ?_⟩
  have h5 : 5 ≤ 2 * m + 1 := by omega
  exact le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) h5)

private lemma four_div_three_mul_lt_one_third_of_five_le {q : ℕ} (hq : 5 ≤ q) :
    4 / (3 * (q : ℝ)) < 1 / 3 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3q : (0 : ℝ) < 3 * (q : ℝ) := by linarith
  rw [div_lt_div_iff₀ h3q (by norm_num : (0 : ℝ) < 3)]
  have hq5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  linarith

/-- **Liebeck–Saxl structural reduction for degree $> 276$**: for any finite faithful almost simple
$2$-transitive action $(G, \Omega)$ with $|\Omega| > 276$ and
$\mathrm{Alt}(\Omega) \not\le \mathrm{im}(G)$, one of four explicit alternatives holds:
1. $(G, \Omega)$ is a projective action $\mathrm{PSL}_d(q) \le K \le \mathrm{P\Gamma L}_d(q)$
   with $q \le 4$;
2. $(G, \Omega)$ is a symplectic $2$-transitive action $\mathrm{Sp}_{2m}(2)$ on
   $\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon(2m, 2)$ with $m \ge 3$;
3. there exists $q \ge 5$ such that every nonidentity $x \in G$ satisfies
   $\mathrm{fpr}_\Omega(x) \le 4 / (3 q)$ (covering projective actions with $d \ge 3, q > 4$,
   unitary actions $\mathrm{PSU}_3(q)$, Suzuki actions $\mathrm{Sz}(q)$, and small Ree actions
   ${}^2 G_2(q)$); or
4. $(G, \Omega)$ is permutationally equivalent to a projective line action
   $\mathrm{PSL}_2(q) \le K \le \mathrm{P\Gamma L}_2(q)$ on
   $\mathbb{P}_{\mathbb{F}_q}(\mathbb{F}_q^2)$ ($q > 4$) with socle $\mathrm{PSL}_2(q)$ and degree
   $q + 1$, and every nonidentity $x \in G$ with $\mathrm{fpr}_\Omega(x) > 4 / (3 q)$ fixes either
   $2$ points or $q_0 + 1$ points for some prime power $q_0$ and exponent $r \ge 2$ with
   $q_0^r = q$. -/
@[megatheorem_corollary]
theorem liebeckSaxl_almostSimpleTwoTransitiveAction_gt_276 {G : Type*} {Ω : Type*} [Group G]
    [MulAction G Ω] (hAS : IsAlmostSimpleTwoTransitiveAction G Ω) (hdeg : 276 < Nat.card Ω)
    (hnalt : ¬ ∀ [Fintype Ω] [DecidableEq Ω], alternatingGroup Ω ≤ (toPermHom G Ω).range) :
    (∃ (d : ℕ) (q : TauCeti.PrimePower), 2 ≤ d ∧ q.card ≤ 4 ∧ (d = 2 → 4 ≤ q.card) ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         ∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup d (GaloisField q.p q.exponent)),
           (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d
             (GaloisField q.p q.exponent)).range ≤ K ∧
           IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
             (Fin d → GaloisField q.p q.exponent)))) ∨
      (∃ (m : ℕ) (ε : Bool), 3 ≤ m ∧
        IsPermActionEquiv G Ω (Matrix.symplecticGroup (Fin m) (ZMod 2))
          (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
            Matrix.SymplecticGroup.symplecticOrthogonalSubgroup ε m)) ∨
      (∃ q : ℕ, 5 ≤ q ∧ ∀ x : G, x ≠ 1 → fixedPointRatio G Ω x ≤ 4 / (3 * (q : ℝ))) ∨
      (∃ q : TauCeti.PrimePower, 4 < q.card ∧ Nat.card Ω = q.card + 1 ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         ∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup 2 (GaloisField q.p q.exponent)),
           (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2
             (GaloisField q.p q.exponent)).range ≤ K ∧
           IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
             (Fin 2 → GaloisField q.p q.exponent))) ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         Nonempty (Subgroup.socle G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2)
           (GaloisField q.p q.exponent))) ∧
        (∀ x : G, x ≠ 1 → 4 / (3 * (q.card : ℝ)) < fixedPointRatio G Ω x →
          Nat.card (fixedBy Ω x) = 2 ∨
          ∃ q₀ r : ℕ, IsPrimePow q₀ ∧ 2 ≤ r ∧ q₀ ^ r = q.card ∧
            Nat.card (fixedBy Ω x) = q₀ + 1)) := by
  classical
  rw [isAlmostSimpleTwoTransitiveAction_iff] at hAS
  obtain ⟨hfinΩ, hfaith, h2, has, hfam⟩ := hAS
  have hfinG : Finite G := Finite.of_injective (toPermHom G Ω) toPerm_injective
  rcases hfam with ⟨_, halt⟩ | ⟨h15, _⟩ | ⟨d, q, hd, hdq, K, hPSL, hIso⟩ | ⟨h11, _⟩ |
    ⟨h28, _, _⟩ | ⟨m, ε, hm, hIso⟩ | ⟨q, hq, hΩq, hSoc⟩ | ⟨m, hm, hΩm, hSoc⟩ |
    ⟨m, hm, hΩm, hSoc⟩ | ⟨s, hs, _⟩
  · exact (hnalt @halt).elim
  · omega
  · have : Fact q.p.Prime := ⟨q.prime_p⟩
    by_cases hq4 : q.card ≤ 4
    · exact Or.inl ⟨d, q, hd, hq4, hdq, K, hPSL, hIso⟩
    · have hq_gt4 : 4 < q.card := by omega
      have hcardF : Nat.card (GaloisField q.p q.exponent) = q.card := by
        rw [GaloisField.card q.p q.exponent q.exponent_pos.ne', TauCeti.PrimePower.card_def]
      rcases eq_or_lt_of_le hd with rfl | hd3
      · right; right; right
        have hΩ_card : Nat.card Ω = q.card + 1 := by
          rw [hIso.natCard_carrier_eq, Projectivization.natCard_fin_two, hcardF]
        have hSoc : Nonempty (Subgroup.socle G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2)
            (GaloisField q.p q.exponent)) := by
          obtain ⟨φ, _, _⟩ := hIso
          have hsocK := Matrix.ProjectiveGammaLinearGroup.socle_of_psl_le_projectiveGamma_finTwo
            (K := GaloisField q.p q.exponent) (by omega) K hPSL
          obtain ⟨eK⟩ := hsocK.2
          have eSoc : Subgroup.socle G ≃* Subgroup.socle K :=
            { toFun := fun g ↦ ⟨φ g.val, by
                have hmap := φ.map_socle
                have hmem : φ g.val ∈ (Subgroup.socle G).map (φ : G →* K) :=
                    ⟨g.val, g.property, rfl⟩
                rwa [hmap] at hmem⟩
              invFun := fun k ↦ ⟨φ.symm k.val, by
                have hmap := φ.symm.map_socle
                have hmem : φ.symm k.val ∈ (Subgroup.socle K).map (φ.symm : K →* G) :=
                  ⟨k.val, k.property, rfl⟩
                rwa [hmap] at hmem⟩
              left_inv := fun g ↦ Subtype.ext (φ.symm_apply_apply g.val)
              right_inv := fun k ↦ Subtype.ext (φ.apply_symm_apply k.val)
              map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _) }
          exact ⟨eSoc.trans eK⟩
        refine ⟨q, hq_gt4, hΩ_card, ⟨K, hPSL, hIso⟩, hSoc, fun x hx hfpr ↦ ?_⟩
        obtain ⟨φ, e, heq⟩ := hIso
        have hfix_card : Nat.card (fixedBy Ω x) =
            Nat.card (fixedBy (Projectivization (GaloisField q.p q.exponent)
              (Fin 2 → GaloisField q.p q.exponent)) (φ x).val) :=
          Nat.card_congr
            { toFun := fun ⟨ω, hω⟩ ↦ ⟨e ω, by
                rw [mem_fixedBy] at hω ⊢
                exact (heq x ω).symm.trans (congrArg e hω)⟩
              invFun := fun ⟨δ, hδ⟩ ↦ ⟨e.symm δ, by
                rw [mem_fixedBy] at hδ ⊢
                apply e.injective
                rw [heq, e.apply_symm_apply]
                exact hδ⟩
              left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (e.symm_apply_apply ω)
              right_inv := fun ⟨δ, _⟩ ↦ Subtype.ext (e.apply_symm_apply δ) }
        have hφx1 : (φ x).val ≠ 1 := fun h1 ↦
          hx (φ.injective (Subtype.ext (by simpa only [map_one, Subgroup.coe_one] using h1)))
        have hfpr_eq : fixedPointRatio G Ω x =
            fixedPointRatio (Matrix.ProjectiveGammaLinearGroup 2 (GaloisField q.p q.exponent))
              (Projectivization (GaloisField q.p q.exponent) (Fin 2 → GaloisField q.p q.exponent))
              (φ x).val := by
          have hperm := fixedPointRatio_congr φ e heq x
          rw [hperm, fixedPointRatio_def, fixedPointRatio_def]
          rfl
        rw [hfpr_eq] at hfpr
        rcases Matrix.ProjectiveGammaLinearGroup.projective_finTwo_fixedBy_dichotomy hφx1 with
          hle2 | ⟨q₀, r, hr2, hq₀r, hfix_eq⟩
        · rw [← hfix_card] at hle2
          have hlt2 : ¬ Nat.card (fixedBy Ω x) < 2 := by
            intro hlt1
            have hcard_lt2 : Nat.card (fixedBy Ω x) ≤ 1 := by omega
            have hfpr_le : fixedPointRatio
                (Matrix.ProjectiveGammaLinearGroup 2 (GaloisField q.p q.exponent))
                (Projectivization (GaloisField q.p q.exponent) (Fin 2 → GaloisField q.p q.exponent))
                (φ x).val ≤ 1 / ((q.card : ℝ) + 1) := by
              rw [fixedPointRatio_def, Projectivization.natCard_fin_two, hcardF, ← hfix_card]
              have hnum : (Nat.card (fixedBy Ω x) : ℝ) ≤ 1 := by exact_mod_cast hcard_lt2
              have hden : (0 : ℝ) < (q.card : ℝ) + 1 := by
                have : (0 : ℝ) ≤ (q.card : ℝ) := Nat.cast_nonneg _
                linarith
              simpa only [Nat.cast_add, Nat.cast_one] using div_le_div_of_nonneg_right hnum hden.le
            have hcmp : 1 / ((q.card : ℝ) + 1) ≤ 4 / (3 * (q.card : ℝ)) := by
              have hqR : (0 : ℝ) < (q.card : ℝ) := Nat.cast_pos.mpr (by omega)
              rw [div_le_div_iff₀ (by linarith) (by linarith)]
              linarith
            linarith
          left; omega
        · right
          have hq₀_pp : IsPrimePow q₀ := by
            have hq_pp : IsPrimePow q.card := q.isPrimePow_card
            have hq₀_dvd : q₀ ∣ q.card := by
              rw [← hcardF, ← hq₀r]
              exact dvd_pow_self q₀ (by omega)
            rw [isPrimePow_nat_iff] at hq_pp ⊢
            rcases hq_pp with ⟨p, k, hp, _, hpk⟩
            rw [← hpk] at hq₀_dvd
            obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hq₀_dvd
            have hm_pos : 0 < m := by
              by_contra h0
              have hm0 : m = 0 := by omega
              rw [hm0, pow_zero] at hm_eq
              have hq_one : q.card = 1 := by
                rw [← hcardF, ← hq₀r, hm_eq, one_pow]
              omega
            exact ⟨p, m, hp, hm_pos, hm_eq.symm⟩
          refine ⟨q₀, r, hq₀_pp, hr2, hcardF ▸ hq₀r, hfix_card ▸ hfix_eq⟩
      · right; right; left
        refine ⟨q.card, hq_gt4, fun x hx ↦ ?_⟩
        obtain ⟨φ, e, heq⟩ := hIso
        have hφx1 : (φ x).val ≠ 1 := fun h1 ↦
          hx (φ.injective (Subtype.ext (by simpa only [map_one, Subgroup.coe_one] using h1)))
        open PaperLib.Matrix.ProjectiveGammaLinearGroup in
        have hle := projective_fpr_le_four_div_three_mul_of_three_le
          hd3 (hcardF.symm ▸ hq_gt4) hφx1
        have hfpr_eq : fixedPointRatio G Ω x =
            fixedPointRatio (Matrix.ProjectiveGammaLinearGroup d (GaloisField q.p q.exponent))
              (Projectivization (GaloisField q.p q.exponent) (Fin d → GaloisField q.p q.exponent))
              (φ x).val := by
          have hperm := fixedPointRatio_congr φ e heq x
          rw [hperm, fixedPointRatio_def, fixedPointRatio_def]
          rfl
        rw [hfpr_eq, ← hcardF]
        exact hle
  · omega
  · omega
  · exact Or.inr (Or.inl ⟨m, ε, hm, hIso⟩)
  · right; right; left
    have hq7 : 7 ≤ q.card := natCard_psuThree_gt_276_bounds hq (hΩq ▸ hdeg)
    refine ⟨q.card, by omega, fun x hx ↦ ?_⟩
    exact liebeckSaxl_unitary_suzuki_ree_fpr has h2
      (Or.inl ⟨q, hq, rfl, hΩq, hSoc⟩) hx
  · right; right; left
    obtain ⟨_, hq32⟩ := natCard_suzuki_gt_276 hm (hΩm ▸ hdeg)
    refine ⟨2 ^ (2 * m + 1), by omega, fun x hx ↦ ?_⟩
    exact liebeckSaxl_unitary_suzuki_ree_fpr has h2
      (Or.inr (Or.inl ⟨m, hm, rfl, hΩm, hSoc⟩)) hx
  · right; right; left
    have hq27 : 27 ≤ 3 ^ (2 * m + 1) := by
      have h3 : 3 ≤ 2 * m + 1 := by omega
      exact le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) h3)
    refine ⟨3 ^ (2 * m + 1), by omega, fun x hx ↦ ?_⟩
    exact liebeckSaxl_unitary_suzuki_ree_fpr has h2
      (Or.inr (Or.inr ⟨m, hm, rfl, hΩm, hSoc⟩)) hx
  · rcases hs with ⟨_, h11 | h12⟩ | ⟨_, h12⟩ | ⟨_, h22⟩ | ⟨_, h23⟩ | ⟨_, h24⟩ |
      ⟨_, h176⟩ | ⟨_, h276⟩ <;> omega

/-- **Degree-$> 276$ fixed-point-ratio exclusion at $1 / 3$ outside alternating and symplectic
actions**: if $(G, \Omega)$ is an action in `MulAction.IsAlmostSimpleTwoTransitiveAction` with
$|\Omega| > 276$, $\mathrm{Alt}(\Omega) \not\le \mathrm{im}(G)$, and $(G, \Omega)$ is not
permutationally equivalent to $\mathrm{Sp}_{2m}(2)$ acting on
$\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon(2m, 2)$ ($m \ge 3$), then no element $x \in G$ has
$\mathrm{fpr}_\Omega(x) = 1 / 3$. -/
@[megatheorem_corollary]
theorem almostSimpleTwoTransitiveAction_fpr_ne_one_third_of_gt_276_of_not_sp
    {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]
    (hAS : IsAlmostSimpleTwoTransitiveAction G Ω) (hdeg : 276 < Nat.card Ω)
    (hnalt : ¬ ∀ [Fintype Ω] [DecidableEq Ω], alternatingGroup Ω ≤ (toPermHom G Ω).range)
    (hnsp : ¬ ∃ (m : ℕ) (ε : Bool), 3 ≤ m ∧
      IsPermActionEquiv G Ω (Matrix.symplecticGroup (Fin m) (ZMod 2))
        (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
          Matrix.SymplecticGroup.symplecticOrthogonalSubgroup ε m))
    (x : G) :
    fixedPointRatio G Ω x ≠ 1 / 3 := by
  have : Finite Ω := (isAlmostSimpleTwoTransitiveAction_iff G Ω).mp hAS |>.1
  have : Nonempty Ω := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card Ω)).1
  by_cases hx1 : x = 1
  · subst hx1
    rw [fixedPointRatio_one]
    norm_num
  rcases liebeckSaxl_almostSimpleTwoTransitiveAction_gt_276 hAS hdeg hnalt with
    ⟨d, q, hd, _, _, K, _, hIso⟩ | ⟨m, ε, hm, hIso⟩ | ⟨q, hq5, hbound⟩ |
      ⟨q, hq4, hΩq, _, _, hPSL⟩
  · have : Fact q.p.Prime := ⟨q.prime_p⟩
    have hdegP : 276 < Nat.card (Projectivization (GaloisField q.p q.exponent)
        (Fin d → GaloisField q.p q.exponent)) := by
      rw [← hIso.natCard_carrier_eq]
      exact hdeg
    exact fixedPointRatio_ne_one_third_of_isPermActionEquiv hIso
      (fixedPointRatio_ne_one_third_of_subgroup K
        (Matrix.ProjectiveGammaLinearGroup.projective_fpr_ne_one_third_of_gt_276 hd hdegP)) x
  · exact (hnsp ⟨m, ε, hm, hIso⟩).elim
  · exact ne_of_lt ((hbound x hx1).trans_lt (four_div_three_mul_lt_one_third_of_five_le hq5))
  · by_cases hle : fixedPointRatio G Ω x ≤ 4 / (3 * (q.card : ℝ))
    · exact ne_of_lt (hle.trans_lt (four_div_three_mul_lt_one_third_of_five_le (by omega)))
    · have hgt : 4 / (3 * (q.card : ℝ)) < fixedPointRatio G Ω x := lt_of_not_ge hle
      have h3F_lt : 3 * Nat.card (fixedBy Ω x) < Nat.card Ω := by
        rcases hPSL x hx1 hgt with hfix2 | ⟨q₀, r, _, hr2, hq₀r, hfix⟩
        · rw [hfix2]
          omega
        · rw [hfix, hΩq, ← hq₀r]
          have hq₀_pos : 1 ≤ q₀ := by
            by_contra h0
            have hqz : q₀ = 0 := by omega
            have hpow0 : 0 ^ r = 0 := zero_pow (by omega)
            rw [hqz, hpow0] at hq₀r
            omega
          have hsq : q₀ ^ 2 ≤ q₀ ^ r := Nat.pow_le_pow_right hq₀_pos hr2
          by_cases hq₀3 : q₀ ≤ 3
          · have : 3 * (q₀ + 1) ≤ 12 := by omega
            omega
          · nlinarith
      have hΩpos : (0 : ℝ) < (Nat.card Ω : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [fixedPointRatio_def, ne_iff_lt_or_gt]
      left
      rw [div_lt_div_iff₀ hΩpos (by norm_num : (0 : ℝ) < 3)]
      exact_mod_cast (by omega : Nat.card (fixedBy Ω x) * 3 < 1 * Nat.card Ω)

end Corollaries

/-! ### Section 4: Unmarked (under standard Lean axioms) base-case, sharpness, and witness theorems
-/

section StandardAxiomsWitnesses

/-- **Unconditional (under standard Lean axioms) base case** for
`MulAction.cameronPraeger_almostSimpleTwoTransitiveAction`: $\mathrm{Alt}(5)$ acting naturally on
`Fin 5` satisfies both `PaperLib.MulAction.IsAlmostSimpleTwoTransitive` and
`MulAction.IsAlmostSimpleTwoTransitiveAction`. -/
theorem cameronPraeger_action_baseCase_alternating_finFive :
    PaperLib.MulAction.IsAlmostSimpleTwoTransitive (alternatingGroup (Fin 5)) (Fin 5) ∧
      IsAlmostSimpleTwoTransitiveAction (alternatingGroup (Fin 5)) (Fin 5) := by
  have hAS := PaperLib.MulAction.isAlmostSimpleTwoTransitive_alternatingGroup_fin_five
  refine ⟨hAS, ?_⟩
  rw [isAlmostSimpleTwoTransitiveAction_iff]
  refine ⟨hAS.1, hAS.2.1, hAS.2.2.1, hAS.2.2.2.1, Or.inl ⟨?_, ?_⟩⟩
  · rw [Nat.card_fin]
  · intro instF instD σ hσ
    have hsubF : instF = Fin.fintype 5 := Subsingleton.elim _ _
    have hsubD : instD = instDecidableEqFin 5 := Subsingleton.elim _ _
    subst hsubF hsubD
    exact ⟨⟨σ, hσ⟩, Equiv.ext fun _ ↦ rfl⟩

/-- **Unconditional (under standard Lean axioms) sharpness counterexample** for dropping
  $2$-transitivity or
almost simplicity in `PaperLib.MulAction.cameronPraeger_almostSimpleTwoTransitiveAction`,
`PaperLib.MulAction.cameronPraeger_doublyTransitiveAction`, and
`PaperLib.MulAction.liebeckSaxl_unitary_suzuki_ree_fpr`: the cyclic subgroup
$C_4 = \langle x \mapsto x + 1 \rangle \le \mathrm{Sym}(\mathbb{Z}/4\mathbb{Z})$ is faithful and
$1$-transitive on $4$ points, yet is neither $2$-transitive, affine $2$-transitive, nor in
`MulAction.IsAlmostSimpleTwoTransitiveAction`, and fails `Group.IsAlmostSimple`. -/
theorem cameronPraeger_action_sharpness_zmod_four :
    let C₄ : Subgroup (Equiv.Perm (ZMod 4)) := Subgroup.zpowers (Equiv.addLeft (1 : ZMod 4))
    Nat.card (ZMod 4) = 4 ∧ FaithfulSMul C₄ (ZMod 4) ∧ IsPretransitive C₄ (ZMod 4) ∧
      ¬ IsMultiplyPretransitive C₄ (ZMod 4) 2 ∧
      ¬ PaperLib.MulAction.IsAffineTwoTransitive C₄ (ZMod 4) ∧
      ¬ IsAlmostSimpleTwoTransitiveAction C₄ (ZMod 4) ∧ ¬ Group.IsAlmostSimple C₄ := by
  intro C₄
  obtain ⟨_, htrans, hnot2, hnotAff, _⟩ :=
    PaperLib.MulAction.cameronPraeger_sharpness_zpowers_addLeft_zmod_four
  have hnotSimp : ¬ Group.IsAlmostSimple C₄ := fun hS ↦
    (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp
      hS).isNonabelianSimple.not_isMulCommutative inferInstance
  exact ⟨Nat.card_zmod 4, inferInstance, htrans, hnot2, hnotAff,
    fun hAct ↦ hnot2 ((isAlmostSimpleTwoTransitiveAction_iff C₄ (ZMod 4)).mp hAct).2.2.1,
    hnotSimp⟩

/-- **Unconditional (under standard Lean axioms) concrete projective witness**: over $\mathbb{F}_5$
  in
dimension $3$, $|\mathbb{P}_{\mathbb{F}_5}(\mathbb{F}_5^3)| = 31$,
$\mathrm{P\Gamma L}_3(\mathbb{F}_5)$ acts faithfully, and every nonidentity element
$g \in \mathrm{P\Gamma L}_3(\mathbb{F}_5)$ satisfies $\mathrm{fpr}(g) \le 4 / (3 \cdot 5)$ and
$\mathrm{fpr}(g) < 1 / 3$. -/
private theorem projectiveGamma_finThree_zmodFive_fpr_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Nat.card (Projectivization (ZMod 5) (Fin 3 → ZMod 5)) = 31 ∧
      FaithfulSMul (Matrix.ProjectiveGammaLinearGroup 3 (ZMod 5))
        (Projectivization (ZMod 5) (Fin 3 → ZMod 5)) ∧
      (∀ g : Matrix.ProjectiveGammaLinearGroup 3 (ZMod 5), g ≠ 1 →
        fixedPointRatio (Matrix.ProjectiveGammaLinearGroup 3 (ZMod 5))
          (Projectivization (ZMod 5) (Fin 3 → ZMod 5)) g ≤ 4 / (3 * (5 : ℝ)) ∧
        fixedPointRatio (Matrix.ProjectiveGammaLinearGroup 3 (ZMod 5))
          (Projectivization (ZMod 5) (Fin 3 → ZMod 5)) g < 1 / 3) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hcard : Nat.card (Projectivization (ZMod 5) (Fin 3 → ZMod 5)) = 31 := by
    rw [Projectivization.natCard_fin, Nat.card_zmod]
    decide
  have hq : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  refine ⟨hcard, Matrix.ProjectiveGammaLinearGroup.faithfulSMul (d := 3) (by decide),
    fun g hg ↦ ?_⟩
  have h1 :=
    PaperLib.Matrix.ProjectiveGammaLinearGroup.projective_fpr_le_four_div_three_mul_of_three_le
      (d := 3) (K := ZMod 5) (by decide) (by rw [hq]; omega) hg
  rw [hq] at h1
  refine ⟨by simpa only [Nat.cast_ofNat] using h1, ?_⟩
  exact Matrix.ProjectiveGammaLinearGroup.projective_fpr_lt_one_third_of_three_le
    (d := 3) (K := ZMod 5) (by decide) (by rw [hq]; omega)
    (by rintro ⟨_, h4⟩; rw [hq] at h4; omega) hg

end StandardAxiomsWitnesses

end PaperLib.MulAction
