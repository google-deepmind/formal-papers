module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Burness–Guralnick Fixed-Point-Ratio Bounds for Primitive and Almost Simple Groups

This module provides the canonical `PaperLib` interface to the sharp fixed-point-ratio bounds
of Burness and Guralnick (Adv. Math. **411**, 2022) and Guralnick and Magaard (J. Algebra **207**,
1998) for finite primitive and almost simple permutation groups, together with $2$-pretransitive
specialization corollaries and unmarked witnesses (under standard Lean axioms):

1. **Unified primitive prime-order bound
   (`PaperLib.MulAction.burnessGuralnick_primitive_primeOrder_fpr`)**: for any finite faithful
   preprimitive permutation group $(G, \Omega)$ and any element $x \in G$ of prime order $p$,
   either $\mathrm{fpr}(x) \le 1 / p$, $(G, \Omega)$ is an alternating product action
   `MulAction.IsAltProductAction G Ω` ($e \ge 1$, $1 \le \ell < M / 2$, $M \ge 5$), $p = 2$ and
   $\mathrm{fpr}(x) \le 4 / 7$, or $(G, \Omega, x, p)$ belongs to the product-action Table 1
   odd-prime exceptions `PaperLib.MulAction.IsBGTableOneOddProductException G Ω x p`
   ($\mathrm{Sp}_6(2)^e$ on $28^e$ points at $p = 3$ with $\mathrm{fpr}(x) = 5/14$, or
   $\mathrm{PSL}_2(2^f)^e$ on $(2^f + 1)^e$ points at a Mersenne prime $p = 2^f - 1$ with
   $f \ge 3$ and $\mathrm{fpr}(x) = 2 / (2^f + 1)$).
2. **Product-action and almost simple odd-prime corollaries (`@[megatheorem_corollary]`)**:
   `PaperLib.MulAction.burnessGuralnick_productAction` (Corollary 2:
   $\mathrm{fpr}(x) \le 1/\sqrt{p + 1}$ outside alternating product actions) and
   `PaperLib.MulAction.burnessGuralnick_almostSimple_oddPrime_fpr` (Corollary 3:
   $\mathrm{fpr}(x) \le 1 / p$ for almost simple groups at odd primes $p \ge 3$ outside
   alternating subset actions and `PaperLib.MulAction.IsBGTableOneOddException`).
3. **$2$-pretransitive collapse corollaries (`@[megatheorem_corollary]`, in
   `namespace PaperLib.MulAction`)**:
   `alternatingGroup_le_range_of_twoPretransitive_of_primeOrder_gt_invSqrt`,
   `orderThree_almostSimple_primitive_of_oneThird_lt_fpr`,
   `orderThree_almostSimple_twoPretransitive_of_oneThird_lt_fpr`,
   `alternatingGroup_le_range_of_almostSimple_twoPretransitive_of_five_le`, and
   `alternatingGroup_le_range_of_almostSimple_twoPretransitive_order_five_or_seven`.
4. **Unmarked witnesses (under standard Lean axioms)**:
   - `PaperLib.MulAction.burnessGuralnick_baseCase_alternating_finFive` (unconditional base-case
     witness for `alternatingGroup (Fin 5)` on `Fin 5` with an order-$3$ element of ratio
     $2/5 > 1/3$);
   - `PaperLib.MulAction.burnessGuralnick_sharpness_imprimitive_s2_wr_s3` (sharpness
     counterexample showing that dropping preprimitivity allows a transitive faithful imprimitive
     wreath product $\mathrm{Sym}(2) \wr \mathrm{Sym}(3)$ on $6$ points with an involution of
     fixed-point ratio $2/3 > 4/7$ outside `MulAction.IsAltProductAction`);
   - `PaperLib.MulAction.burnessGuralnick_sharpness_nonAlmostSimple_s7_wr_s2` (sharpness
     counterexample showing that dropping `Group.IsAlmostSimple` allows a finite faithful
     preprimitive product wreath group $\mathrm{Sym}(7) \wr \mathrm{Sym}(2)$ on $49$ points with
     an order-$3$ element of fixed-point ratio $4/7 > 1/3$ outside `MulAction.IsAltSubsetAction`
     and `PaperLib.MulAction.IsBGTableOneOddException`).

## Main declarations

All public declarations below live in `namespace PaperLib.MulAction`:

- `IsBGTableOneOddProductException`, `isBGTableOneOddProductException_def`,
  `isBGTableOneOddProductException_iff`, `burnessGuralnick_primitive_primeOrder_fpr`
- `burnessGuralnick_productAction`
- `IsBGTableOneOddException`, `isBGTableOneOddException_def`, `isBGTableOneOddException_iff`
- `burnessGuralnick_almostSimple_oddPrime_fpr`
- `alternatingGroup_le_range_of_twoPretransitive_of_primeOrder_gt_invSqrt`
- `orderThree_almostSimple_primitive_of_oneThird_lt_fpr`
- `orderThree_almostSimple_twoPretransitive_of_oneThird_lt_fpr`
- `alternatingGroup_le_range_of_almostSimple_twoPretransitive_of_five_le`
- `alternatingGroup_le_range_of_almostSimple_twoPretransitive_order_five_or_seven`
- `burnessGuralnick_baseCase_alternating_finFive`
- `burnessGuralnick_sharpness_imprimitive_s2_wr_s3`
- `burnessGuralnick_sharpness_nonAlmostSimple_s7_wr_s2`

## References

- T. C. Burness and R. M. Guralnick, *Fixed point ratios for finite primitive groups and
  applications*, Advances in Mathematics **411** (2022), Part B, Paper No. 108778, Theorem 1,
  Corollaries 1–3, Remark 2, and Table 1 (pp. 3–6), DOI `10.1016/j.aim.2022.108778`.
- R. M. Guralnick and K. Magaard, *On the minimal degree of a primitive permutation group*,
  Journal of Algebra **207** (1998), no. 1, 127–145, Theorem 1, DOI `10.1006/jabr.1998.7451`.
- M. W. Liebeck and J. Saxl, *Minimal degrees of primitive permutation groups, with an application
  to monodromy groups of covers of Riemann surfaces*, Proc. London Math. Soc. (3) **63** (1991),
  no. 2, 266–314, DOI `10.1112/plms/s3-63.2.266`.
* Benjamin Marsh, *Cyclic Shuffle Groups: Universal Two-Transitivity and Complete
  Classification*, arXiv:2608.12526 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace MulAction

section UnifiedMegatheorem

universe u v

/-- Product-action odd-prime ($p \ge 3$) exceptions in Table 1 of Burness and Guralnick
(*Fixed point ratios for finite primitive groups and applications*, Advances in Mathematics
**411** (2022), Paper No. 108778, Theorem 1, Corollaries 1–3, and Table 1, pp. 3–6,
DOI `10.1016/j.aim.2022.108778`) where a finite faithful primitive permutation group $(G, \Omega)$
outside alternating product actions admits an element $x \in G$ of odd prime order $p \ge 3$ with
$\mathrm{fpr}(x) > 1 / p$: there exists $e \ge 1$ such that either
1. $p = 3$, $|\Omega| = 28^e$, $\mathrm{Soc}(G) \cong \mathrm{Sp}_6(2)^e$, and
   $\mathrm{fpr}(x) = 5 / 14$; or
2. $p = 2^f - 1$ ($f \ge 3$), $|\Omega| = (2^f + 1)^e$,
   $\mathrm{Soc}(G) \cong \mathrm{PSL}_2(2^f)^e$, and $\mathrm{fpr}(x) = 2 / (2^f + 1)$. -/
def IsBGTableOneOddProductException (G Ω : Type*) [Group G] [_root_.MulAction G Ω]
    (x : G) (p : ℕ) : Prop :=
  ∃ e : ℕ, 1 ≤ e ∧
    ((p = 3 ∧ Nat.card Ω = 28 ^ e ∧
        Nonempty (Subgroup.socle G ≃* (Fin e → Matrix.symplecticGroup (Fin 3) (ZMod 2))) ∧
        PaperLib.MulAction.fixedPointRatio G Ω x = 5 / 14) ∨
      (∃ f : ℕ, 3 ≤ f ∧ p = 2 ^ f - 1 ∧ Nat.card Ω = (2 ^ f + 1) ^ e ∧
        (have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
         Nonempty
           (Subgroup.socle G ≃*
             (Fin e → Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 f)))) ∧
        PaperLib.MulAction.fixedPointRatio G Ω x = 2 / (((2 ^ f + 1 : ℕ) : ℝ))))

/-- Definitional equality unfolding `PaperLib.MulAction.IsBGTableOneOddProductException`. -/
theorem isBGTableOneOddProductException_def (G Ω : Type*) [Group G] [_root_.MulAction G Ω]
    (x : G) (p : ℕ) :
    IsBGTableOneOddProductException G Ω x p =
      (∃ e : ℕ, 1 ≤ e ∧
        ((p = 3 ∧ Nat.card Ω = 28 ^ e ∧
            Nonempty (Subgroup.socle G ≃* (Fin e → Matrix.symplecticGroup (Fin 3) (ZMod 2))) ∧
            PaperLib.MulAction.fixedPointRatio G Ω x = 5 / 14) ∨
          (∃ f : ℕ, 3 ≤ f ∧ p = 2 ^ f - 1 ∧ Nat.card Ω = (2 ^ f + 1) ^ e ∧
            (have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
             Nonempty
               (Subgroup.socle G ≃*
                 (Fin e → Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 f)))) ∧
            PaperLib.MulAction.fixedPointRatio G Ω x = 2 / (((2 ^ f + 1 : ℕ) : ℝ))))) := by
  unfold IsBGTableOneOddProductException
  rfl

/-- Characterization of `PaperLib.MulAction.IsBGTableOneOddProductException`. -/
@[grind =]
theorem isBGTableOneOddProductException_iff (G Ω : Type*) [Group G] [_root_.MulAction G Ω]
    (x : G) (p : ℕ) :
    IsBGTableOneOddProductException G Ω x p ↔
      ∃ e : ℕ, 1 ≤ e ∧
        ((p = 3 ∧ Nat.card Ω = 28 ^ e ∧
            Nonempty (Subgroup.socle G ≃* (Fin e → Matrix.symplecticGroup (Fin 3) (ZMod 2))) ∧
            PaperLib.MulAction.fixedPointRatio G Ω x = 5 / 14) ∨
          (∃ f : ℕ, 3 ≤ f ∧ p = 2 ^ f - 1 ∧ Nat.card Ω = (2 ^ f + 1) ^ e ∧
            (have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
             Nonempty
               (Subgroup.socle G ≃*
                 (Fin e → Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 f)))) ∧
            PaperLib.MulAction.fixedPointRatio G Ω x = 2 / (((2 ^ f + 1 : ℕ) : ℝ)))) := by
  rw [isBGTableOneOddProductException_def]

/-- **Burness–Guralnick primitive prime-order fixed-point-ratio bound**: for any finite faithful
preprimitive permutation group $(G, \Omega)$ and any element $x \in G$ of prime order $p$, at
least one of the following holds:
1. $\mathrm{fpr}(x) \le 1 / p$;
2. $(G, \Omega)$ is permutationally equivalent to an alternating product action
   `MulAction.IsAltProductAction G Ω` ($e \ge 1$, $1 \le \ell < M / 2$, $M \ge 5$);
3. $p = 2$ and $\mathrm{fpr}(x) \le 4 / 7$; or
4. $(G, \Omega, x, p)$ lies in the product-action odd-prime Table 1 exceptions
   `PaperLib.MulAction.IsBGTableOneOddProductException G Ω x p`.

References:
- T. C. Burness and R. M. Guralnick, *Fixed point ratios for finite primitive groups and
  applications*, Advances in Mathematics **411** (2022), Part B, Paper No. 108778, Theorem 1,
  Corollaries 1–3, Remark 2, and Table 1 (pp. 3–6), DOI `10.1016/j.aim.2022.108778`.
- R. M. Guralnick and K. Magaard, *On the minimal degree of a primitive permutation group*,
  Journal of Algebra **207** (1998), no. 1, 127–145, Theorem 1, DOI `10.1006/jabr.1998.7451`.

Justification:
Proving this unified bound from first principles requires the Classification of Finite Simple
Groups (CFSG), the full O'Nan–Scott reduction for finite primitive permutation groups,
Aschbacher's maximal-subgroup theorem for classical groups, and the case-by-case fixed-point-ratio
estimates across all alternating, sporadic, classical, and exceptional simple groups of Lie type
established in Burness–Guralnick (Adv. Math. **411**, 2022, 108778), Guralnick–Magaard
(J. Algebra **207**, 1998), and Liebeck–Saxl (Proc. LMS **63**, 1991), representing far more than
5,000 lines of unavailable finite-simple-group classification and representation-theoretic
infrastructure. -/
megatheorem burnessGuralnick_primitive_primeOrder_fpr
    {G : Type u} {Ω : Type v} [Group G] [Finite G] [_root_.MulAction G Ω] [FaithfulSMul G Ω]
    [Finite Ω] (hprim : _root_.MulAction.IsPreprimitive G Ω) {p : ℕ} (hp : p.Prime)
    {x : G} (hx : orderOf x = p) :
    PaperLib.MulAction.fixedPointRatio G Ω x ≤ 1 / (p : ℝ) ∨
      _root_.MulAction.IsAltProductAction G Ω ∨
      (p = 2 ∧ PaperLib.MulAction.fixedPointRatio G Ω x ≤ 4 / 7) ∨
      IsBGTableOneOddProductException G Ω x p

end UnifiedMegatheorem

open _root_.MulAction

section CorollariesFromUnified

universe u v

private lemma eq_one_of_isSimpleGroup_pi_fin {e : ℕ} {T : Type*} [Group T] (he : 1 ≤ e)
    (hS : IsSimpleGroup (Fin e → T)) : e = 1 := by
  by_contra hne
  have he2 : 2 ≤ e := by omega
  have hntPi : Nontrivial (Fin e → T) := hS.toNontrivial
  obtain ⟨f, g, hfg⟩ := exists_pair_ne (Fin e → T)
  have hntT : Nontrivial T := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hfg (funext fun _ ↦ Subsingleton.elim _ _)
  obtain ⟨t, ht1⟩ := exists_ne (1 : T)
  let i₀ : Fin e := ⟨0, by omega⟩
  let i₁ : Fin e := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  let φ : (Fin e → T) →* T := Pi.evalMonoidHom (fun _ : Fin e ↦ T) i₀
  rcases hS.eq_bot_or_eq_top_of_normal φ.ker with hbot | htop
  · let u : Fin e → T := Pi.mulSingle i₁ t
    have hu_ker : u ∈ φ.ker := by
      change u i₀ = 1
      simp [u, Pi.mulSingle_eq_of_ne hi₀₁]
    rw [hbot, Subgroup.mem_bot] at hu_ker
    have hu1 : u i₁ = (1 : Fin e → T) i₁ := congrFun hu_ker i₁
    simp only [u, Pi.mulSingle_eq_same, Pi.one_apply] at hu1
    exact ht1 hu1
  · let u : Fin e → T := fun _ ↦ t
    have hu_ker : u ∈ φ.ker := htop ▸ Subgroup.mem_top u
    exact ht1 hu_ker

private lemma isAltSubsetAction_of_isAlmostSimple_of_isAltProductAction {G Ω : Type*}
    [Group G] [_root_.MulAction G Ω] (has : Group.IsAlmostSimple G)
    (hprod : IsAltProductAction G Ω) : IsAltSubsetAction G Ω := by
  rw [isAltProductAction_iff] at hprod
  obtain ⟨M, e, ℓ, he, hℓ, h2ℓ, hM, K, hBaseK, hIso⟩ := hprod
  obtain ⟨φG, eΩ0, heq0⟩ := hIso
  have hasK : Group.IsAlmostSimple K := Group.IsAlmostSimple.of_mulEquiv φG
  have he1 : e = 1 := by
    by_contra hne
    have he2 : 2 ≤ e := by omega
    obtain ⟨S, hS⟩ := hasK.exists_isAlmostSimpleSocle
    have : S.Normal := hS.normal
    have hNS : Group.IsNonabelianSimple S := hS.isNonabelianSimple
    let a0 : Fin M := ⟨0, by omega⟩
    let a1 : Fin M := ⟨1, by omega⟩
    let a2 : Fin M := ⟨2, by omega⟩
    have ha01 : a0 ≠ a1 := by intro h; have hv := congrArg Fin.val h; simp [a0, a1] at hv
    have ha12 : a1 ≠ a2 := by intro h; have hv := congrArg Fin.val h; simp [a1, a2] at hv
    have ha02 : a0 ≠ a2 := by intro h; have hv := congrArg Fin.val h; simp [a0, a2] at hv
    let c : Equiv.Perm (Fin M) := Equiv.swap a0 a1 * Equiv.swap a1 a2
    have hc_alt : c ∈ alternatingGroup (Fin M) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap ha01,
        Equiv.Perm.sign_swap ha12]
      decide
    have hc_ne : c a0 ≠ a0 := by
      change Equiv.swap a0 a1 (Equiv.swap a1 a2 a0) ≠ a0
      rw [Equiv.swap_apply_of_ne_of_ne ha01 ha02, Equiv.swap_apply_left]
      exact ha01.symm
    let i₀ : Fin e := ⟨0, by omega⟩
    let i₁ : Fin e := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
    let B₀ : Subgroup K :=
      { carrier := {w | w.val.right = 1 ∧ ∀ i : Fin e, w.val.left i ∈ alternatingGroup (Fin M)}
        one_mem' := ⟨rfl, fun _ ↦ Subgroup.one_mem _⟩
        mul_mem' := fun {a b} ha hb ↦
          ⟨by simp [ha.1, hb.1], fun i ↦ by
            rw [Subgroup.coe_mul, TauCeti.PermutationWreathProduct.mul_left, ha.1]
            exact Subgroup.mul_mem _ (ha.2 i) (hb.2 _)⟩
        inv_mem' := fun {a} ha ↦
          ⟨by simp [ha.1], fun i ↦ by
            rw [Subgroup.coe_inv, TauCeti.PermutationWreathProduct.inv_left, ha.1]
            exact Subgroup.inv_mem _ (ha.2 _)⟩ }
    have hB₀_norm : B₀.Normal := by
      refine ⟨fun n hn g ↦ ?_⟩
      change (g * n * g⁻¹).val.right = 1 ∧ ∀ i, (g * n * g⁻¹).val.left i ∈ alternatingGroup (Fin M)
      have hn1 : n.val.right = 1 := hn.1
      refine ⟨by simp [hn1], fun i ↦ ?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left,
        TauCeti.PermutationWreathProduct.inv_left]
      have hgn : (g.val * n.val).right = g.val.right := by
        rw [SemidirectProduct.mul_right, hn1, mul_one]
      have hconj : g.val.left i * n.val.left (g.val.right⁻¹ i) * (g.val.left i)⁻¹ ∈
          alternatingGroup (Fin M) :=
        (alternatingGroup.normal (α := Fin M)).conj_mem _ (hn.2 (g.val.right⁻¹ i)) (g.val.left i)
      simpa only [hgn, Equiv.Perm.smul_def, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
        mul_assoc] using hconj
    let B₀S : Subgroup S := B₀.subgroupOf S
    have hB₀S_norm : B₀S.Normal := Subgroup.normal_subgroupOf
    have hS_right : ∀ s ∈ S, s.val.right = 1 := by
      rcases hNS.eq_bot_or_eq_top_of_normal B₀S with hbot | htop
      · exfalso
        let m₀ : K := ⟨SemidirectProduct.inl (Pi.mulSingle i₀ c), hBaseK i₀ c hc_alt⟩
        have hm₀_B₀ : m₀ ∈ B₀ := ⟨rfl, fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simpa [m₀] using hc_alt
          · simp [m₀, Pi.mulSingle_eq_of_ne hi]⟩
        have hm₀_cent : m₀ ∈ Subgroup.centralizer (S : Set K) := by
          rw [Subgroup.mem_centralizer_iff]
          intro s hs
          have hcommS : s * m₀ * s⁻¹ * m₀⁻¹ ∈ S := by
            have hconj : m₀ * s⁻¹ * m₀⁻¹ ∈ S := hS.normal.conj_mem s⁻¹ (S.inv_mem hs) m₀
            simpa only [mul_assoc] using S.mul_mem hs hconj
          have hcommB : s * m₀ * s⁻¹ * m₀⁻¹ ∈ B₀ :=
            B₀.mul_mem (hB₀_norm.conj_mem m₀ hm₀_B₀ s) (B₀.inv_mem hm₀_B₀)
          have hmem_bot : (⟨s * m₀ * s⁻¹ * m₀⁻¹, hcommS⟩ : S) ∈ (⊥ : Subgroup S) := by
            rw [← hbot]; exact hcommB
          have heq1 : s * m₀ * s⁻¹ * m₀⁻¹ = 1 :=
            congrArg Subtype.val (Subgroup.mem_bot.mp hmem_bot)
          exact mul_inv_eq_iff_eq_mul.mp (eq_of_mul_inv_eq_one heq1)
        rw [hS.centralizer_eq_bot, Subgroup.mem_bot] at hm₀_cent
        have hleft := DFunLike.congr_fun (congrArg (fun w : K ↦ w.val.left i₀) hm₀_cent) a0
        simp only [m₀, SemidirectProduct.left_inl, Pi.mulSingle_eq_same, OneMemClass.coe_one,
          SemidirectProduct.one_left, Pi.one_apply, Equiv.Perm.one_apply] at hleft
        exact hc_ne hleft
      · intro s hs
        have hmem : (⟨s, hs⟩ : S) ∈ B₀S := htop ▸ Subgroup.mem_top _
        exact hmem.1
    let N₀ : Subgroup K :=
      { carrier := {w | w.val.right = 1 ∧ w.val.left i₁ = 1}
        one_mem' := ⟨rfl, rfl⟩
        mul_mem' := fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], by
          rw [Subgroup.coe_mul, TauCeti.PermutationWreathProduct.mul_left, ha.1]
          simp [ha.2, hb.2]⟩
        inv_mem' := fun {a} ha ↦ ⟨by simp [ha.1], by
          rw [Subgroup.coe_inv, TauCeti.PermutationWreathProduct.inv_left, ha.1]
          simp [ha.2]⟩ }
    let N₀S : Subgroup S := N₀.subgroupOf S
    have hN₀S_norm : N₀S.Normal := by
      refine ⟨fun n hn g ↦ ?_⟩
      change (g * n * g⁻¹).val.val.right = 1 ∧ (g * n * g⁻¹).val.val.left i₁ = 1
      have hg1 : g.val.val.right = 1 := hS_right g.val g.property
      have hn1 : n.val.val.right = 1 := hn.1
      have hnl : n.val.val.left i₁ = 1 := hn.2
      refine ⟨by simp [hg1, hn1], ?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left,
        TauCeti.PermutationWreathProduct.inv_left]
      simp [hg1, hn1, hnl]
    rcases hNS.eq_bot_or_eq_top_of_normal N₀S with hbot | htop
    · let m₀ : K := ⟨SemidirectProduct.inl (Pi.mulSingle i₀ c), hBaseK i₀ c hc_alt⟩
      have hm₀_N₀ : m₀ ∈ N₀ := ⟨rfl, by simp [m₀, Pi.mulSingle_eq_of_ne hi₀₁.symm]⟩
      have hm₀_cent : m₀ ∈ Subgroup.centralizer (S : Set K) := by
        rw [Subgroup.mem_centralizer_iff]
        intro s hs
        have hs1 : s.val.right = 1 := hS_right s hs
        have hcommS : s * m₀ * s⁻¹ * m₀⁻¹ ∈ S := by
          have hconj : m₀ * s⁻¹ * m₀⁻¹ ∈ S := hS.normal.conj_mem s⁻¹ (S.inv_mem hs) m₀
          simpa only [mul_assoc] using S.mul_mem hs hconj
        have hcommN : s * m₀ * s⁻¹ * m₀⁻¹ ∈ N₀ := by
          refine N₀.mul_mem ⟨by simp [hs1, hm₀_N₀.1], ?_⟩ (N₀.inv_mem hm₀_N₀)
          rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
            TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left,
            TauCeti.PermutationWreathProduct.inv_left]
          simp [hs1, hm₀_N₀.1, hm₀_N₀.2]
        have hmem_bot : (⟨s * m₀ * s⁻¹ * m₀⁻¹, hcommS⟩ : S) ∈ (⊥ : Subgroup S) := by
          rw [← hbot]; exact hcommN
        have heq1 : s * m₀ * s⁻¹ * m₀⁻¹ = 1 :=
          congrArg Subtype.val (Subgroup.mem_bot.mp hmem_bot)
        exact mul_inv_eq_iff_eq_mul.mp (eq_of_mul_inv_eq_one heq1)
      rw [hS.centralizer_eq_bot, Subgroup.mem_bot] at hm₀_cent
      have hleft := DFunLike.congr_fun (congrArg (fun w : K ↦ w.val.left i₀) hm₀_cent) a0
      simp only [m₀, SemidirectProduct.left_inl, Pi.mulSingle_eq_same, OneMemClass.coe_one,
        SemidirectProduct.one_left, Pi.one_apply, Equiv.Perm.one_apply] at hleft
      exact hc_ne hleft
    · let m₁ : K := ⟨SemidirectProduct.inl (Pi.mulSingle i₁ c), hBaseK i₁ c hc_alt⟩
      have hm₁_cent : m₁ ∈ Subgroup.centralizer (S : Set K) := by
        rw [Subgroup.mem_centralizer_iff]
        intro s hs
        have hsN₀ : s ∈ N₀ := by
          have hmem : (⟨s, hs⟩ : S) ∈ N₀S := htop ▸ Subgroup.mem_top _
          exact hmem
        have hs1 : s.val.right = 1 := hsN₀.1
        have hsl : s.val.left i₁ = 1 := hsN₀.2
        apply Subtype.ext
        apply SemidirectProduct.ext
        · funext i
          rw [Subgroup.coe_mul, Subgroup.coe_mul, TauCeti.PermutationWreathProduct.mul_left,
            TauCeti.PermutationWreathProduct.mul_left]
          by_cases hi : i = i₁
          · subst hi; simp [m₁, hs1, hsl]
          · simp [m₁, hs1, Pi.mulSingle_eq_of_ne hi]
        · simp [m₁, hs1]
      rw [hS.centralizer_eq_bot, Subgroup.mem_bot] at hm₁_cent
      have hleft := DFunLike.congr_fun (congrArg (fun w : K ↦ w.val.left i₁) hm₁_cent) a0
      simp only [m₁, SemidirectProduct.left_inl, Pi.mulSingle_eq_same, OneMemClass.coe_one,
        SemidirectProduct.one_left, Pi.one_apply, Equiv.Perm.one_apply] at hleft
      exact hc_ne hleft
  subst he1
  let ψ : TauCeti.WreathProduct (Equiv.Perm (Fin M)) (Fin 1) ≃* Equiv.Perm (Fin M) :=
    TauCeti.WreathProduct.finOneEquiv
  let K₁ : Subgroup (Equiv.Perm (Fin M)) := K.map ψ.toMonoidHom
  have hAltK₁ : alternatingGroup (Fin M) ≤ K₁ := fun a ha ↦
    ⟨SemidirectProduct.inl (Pi.mulSingle 0 a), hBaseK 0 a ha, by simp [ψ]⟩
  let φK : K ≃* K₁ :=
    { toFun := fun w ↦ ⟨ψ w.val, ⟨w.val, w.property, rfl⟩⟩
      invFun := fun k ↦ ⟨ψ.symm k.val, by
        obtain ⟨w, hw, hψw⟩ :=
            k.property; change ψ w = k.val at hψw; rwa [← hψw, ψ.symm_apply_apply]⟩
      left_inv := fun w ↦ Subtype.ext (ψ.symm_apply_apply w.val)
      right_inv := fun k ↦ Subtype.ext (ψ.apply_symm_apply k.val)
      map_mul' := fun w₁ w₂ ↦ Subtype.ext (map_mul ψ w₁.val w₂.val) }
  let eΩ : (Fin 1 → Set.powersetCard (Fin M) ℓ) ≃ Set.powersetCard (Fin M) ℓ :=
    Equiv.funUnique (Fin 1) (Set.powersetCard (Fin M) ℓ)
  have hIsoOne : IsPermActionEquiv G Ω K₁ (Set.powersetCard (Fin M) ℓ) :=
    ⟨φG.trans φK, eΩ0.trans eΩ, fun g ω ↦ by
      change (eΩ0 (g • ω)) 0 = ψ (φG g).val • (eΩ0 ω) 0
      rw [heq0 g ω]
      change ((φG g).val • eΩ0 ω) 0 = ψ (φG g).val • (eΩ0 ω) 0
      rw [TauCeti.WreathProduct.product_smul, Subsingleton.elim ((φG g).val.right⁻¹ 0) 0,
        TauCeti.WreathProduct.finOneEquiv_apply]⟩
  exact (isAltSubsetAction_iff G Ω).mpr ⟨M, ℓ, hℓ, h2ℓ, hM, K₁, hAltK₁, hIsoOne⟩

/-- **Burness–Guralnick product-action fixed-point-ratio bound** (T. C. Burness and R. M.
Guralnick, *Fixed point ratios for finite primitive groups and applications*, Adv. Math. **411**
(2022), Paper No. 108778, Corollary 2 and Remark 2, p. 5): for any finite faithful preprimitive
permutation group $(G, \Omega)$ and any element $x \in G$ of prime order $p$, either
$\mathrm{fpr}(x) \le 1 / \sqrt{p + 1}$ or $(G, \Omega)$ is permutation-isomorphic to an
alternating product action `MulAction.IsAltProductAction G Ω` ($e \ge 1$, $1 \le \ell < M / 2$,
$M \ge 5$). -/
@[megatheorem_corollary]
theorem burnessGuralnick_productAction
    {G : Type u} {Ω : Type v} [Group G] [Finite G] [_root_.MulAction G Ω] [FaithfulSMul G Ω]
    [Finite Ω] (hprim : IsPreprimitive G Ω) {p : ℕ} (hp : p.Prime) {x : G} (hx : orderOf x = p) :
    fixedPointRatio G Ω x ≤ 1 / Real.sqrt ((p : ℝ) + 1) ∨ IsAltProductAction G Ω := by
  rcases PaperLib.MulAction.burnessGuralnick_primitive_primeOrder_fpr hprim hp hx with
    hle | hprod | ⟨rfl, h47⟩ | hexc
  · left
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hsq_pos : (0 : ℝ) < Real.sqrt ((p : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hle' : 1 / (p : ℝ) ≤ 1 / Real.sqrt ((p : ℝ) + 1) := by
      rw [one_div_le_one_div hp_pos hsq_pos, Real.sqrt_le_iff]
      exact ⟨hp_pos.le, by nlinarith⟩
    exact hle.trans hle'
  · exact Or.inr hprod
  · left
    have hpos : (0 : ℝ) < Real.sqrt (((2 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt (((2 : ℕ) : ℝ) + 1) ≤ 7 / 4 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hmul : (4 : ℝ) * Real.sqrt (((2 : ℕ) : ℝ) + 1) ≤ 7 := by
      calc (4 : ℝ) * Real.sqrt (((2 : ℕ) : ℝ) + 1) ≤ 4 * (7 / 4) :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 7 := by norm_num
    have h47' : (4 : ℝ) / 7 ≤ 1 / Real.sqrt (((2 : ℕ) : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 7) hpos]
      linarith
    exact h47.trans h47'
  · left
    rcases hexc with ⟨_, _, ⟨rfl, _, _, hfpr⟩ | ⟨f, _, rfl, _, _, hfpr⟩⟩
    · rw [hfpr]
      have hsq : Real.sqrt (((3 : ℕ) : ℝ) + 1) = 2 := by
        rw [show (((3 : ℕ) : ℝ) + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      norm_num
    · rw [hfpr]
      have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      have hcast : (((2 ^ f - 1 : ℕ) : ℝ) + 1) = (2 ^ f : ℝ) := by
        rw [Nat.cast_sub h1]
        push_cast
        ring
      rw [hcast]
      have hpos : (0 : ℝ) < (2 ^ f : ℝ) := by positivity
      have hsq_pos : (0 : ℝ) < Real.sqrt (2 ^ f : ℝ) := Real.sqrt_pos.mpr hpos
      have hden_pos : (0 : ℝ) < (((2 ^ f + 1 : ℕ) : ℝ)) := by positivity
      rw [div_le_div_iff₀ hden_pos hsq_pos]
      push_cast
      have hsq : Real.sqrt (2 ^ f : ℝ) ^ 2 = (2 ^ f : ℝ) := Real.sq_sqrt hpos.le
      nlinarith [sq_nonneg (Real.sqrt (2 ^ f : ℝ) - 1)]

/-- Exact odd-prime ($p \ge 3$) classical subspace exceptions in Table 1 of Burness and Guralnick
(*Fixed point ratios for finite primitive groups and applications*, Adv. Math. **411** (2022),
Paper No. 108778, pp. 5–6) where a finite faithful primitive almost simple permutation group
$(G, \Omega)$ admits an element $x \in G$ of prime order $p \ge 3$ with $\mathrm{fpr}(x) > 1 / p$
outside alternating subset actions:
1. $p = 3$, $|\Omega| = 28$, $\mathrm{Soc}(G) \cong \mathrm{Sp}_6(2)$, and
   $\mathrm{fpr}(x) = 5 / 14$; or
2. $p = 2^f - 1$ is a Mersenne prime ($f \ge 3$), $|\Omega| = 2^f + 1$,
   $\mathrm{Soc}(G) \cong \mathrm{PSL}_2(2^f)$, and $\mathrm{fpr}(x) = 2 / (2^f + 1)$. -/
def IsBGTableOneOddException (G Ω : Type*) [Group G] [_root_.MulAction G Ω] (x : G) (p : ℕ) :
    Prop :=
  (p = 3 ∧ Nat.card Ω = 28 ∧
      Nonempty (Subgroup.socle G ≃* Matrix.symplecticGroup (Fin 3) (ZMod 2)) ∧
      fixedPointRatio G Ω x = 5 / 14) ∨
    (∃ f : ℕ, 3 ≤ f ∧ p = 2 ^ f - 1 ∧ Nat.card Ω = 2 ^ f + 1 ∧
      (have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
       Nonempty
         (Subgroup.socle G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 f))) ∧
      fixedPointRatio G Ω x = 2 / (((2 ^ f + 1 : ℕ) : ℝ)))

/-- Definitional equality unfolding `PaperLib.MulAction.IsBGTableOneOddException`. -/
theorem isBGTableOneOddException_def (G Ω : Type*) [Group G] [_root_.MulAction G Ω] (x : G)
    (p : ℕ) :
    IsBGTableOneOddException G Ω x p =
      ((p = 3 ∧ Nat.card Ω = 28 ∧
          Nonempty (Subgroup.socle G ≃* Matrix.symplecticGroup (Fin 3) (ZMod 2)) ∧
          fixedPointRatio G Ω x = 5 / 14) ∨
        (∃ f : ℕ, 3 ≤ f ∧ p = 2 ^ f - 1 ∧ Nat.card Ω = 2 ^ f + 1 ∧
          (have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
           Nonempty
             (Subgroup.socle G ≃*
               Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 f))) ∧
          fixedPointRatio G Ω x = 2 / (((2 ^ f + 1 : ℕ) : ℝ)))) := by
  unfold IsBGTableOneOddException
  rfl

/-- Characterization of `PaperLib.MulAction.IsBGTableOneOddException`. -/
@[grind =]
theorem isBGTableOneOddException_iff (G Ω : Type*) [Group G] [_root_.MulAction G Ω] (x : G)
    (p : ℕ) :
    IsBGTableOneOddException G Ω x p ↔
      (p = 3 ∧ Nat.card Ω = 28 ∧
          Nonempty (Subgroup.socle G ≃* Matrix.symplecticGroup (Fin 3) (ZMod 2)) ∧
          fixedPointRatio G Ω x = 5 / 14) ∨
        (∃ f : ℕ, 3 ≤ f ∧ p = 2 ^ f - 1 ∧ Nat.card Ω = 2 ^ f + 1 ∧
          (have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
           Nonempty
             (Subgroup.socle G ≃*
               Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 f))) ∧
          fixedPointRatio G Ω x = 2 / (((2 ^ f + 1 : ℕ) : ℝ))) := by
  rw [isBGTableOneOddException_def]

/-- **Burness–Guralnick almost simple odd-prime fixed-point-ratio bound** (T. C. Burness and
R. M. Guralnick, *Fixed point ratios for finite primitive groups and applications*, Adv. Math.
**411** (2022), Paper No. 108778, Corollary 3 and Table 1, pp. 5–6): for any finite faithful
preprimitive almost simple permutation group $(G, \Omega)$ and any element $x \in G$ of odd
prime order $p \ge 3$, either $\mathrm{fpr}(x) \le 1 / p$, $(G, \Omega)$ is an alternating
subset action `MulAction.IsAltSubsetAction G Ω`, or $(G, \Omega, x, p)$ lies in the Table 1
classical subspace exceptions `PaperLib.MulAction.IsBGTableOneOddException G Ω x p`. -/
@[megatheorem_corollary]
theorem burnessGuralnick_almostSimple_oddPrime_fpr
    {G : Type u} {Ω : Type v} [Group G] [Finite G] [_root_.MulAction G Ω] [FaithfulSMul G Ω]
    [Finite Ω] (has : Group.IsAlmostSimple G) (hprim : IsPreprimitive G Ω)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {x : G} (hx : orderOf x = p) :
    fixedPointRatio G Ω x ≤ 1 / (p : ℝ) ∨ IsAltSubsetAction G Ω ∨
      IsBGTableOneOddException G Ω x p := by
  rcases PaperLib.MulAction.burnessGuralnick_primitive_primeOrder_fpr hprim hp hx with
    hle | hprod | ⟨hp2, _⟩ | hexc
  · exact Or.inl hle
  · exact Or.inr (Or.inl (isAltSubsetAction_of_isAlmostSimple_of_isAltProductAction has hprod))
  · omega
  · right; right
    have : IsSimpleGroup (Subgroup.socle G) :=
      (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp has).isNonabelianSimple.toIsSimpleGroup
    rcases hexc with ⟨e, he, ⟨rfl, hcard, ⟨eSoc⟩, hfpr⟩ | ⟨f, hf, rfl, hcard, ⟨eSoc⟩, hfpr⟩⟩
    · have he1 : e = 1 := eq_one_of_isSimpleGroup_pi_fin he eSoc.symm.isSimpleGroup
      subst he1
      rw [pow_one] at hcard
      exact Or.inl ⟨rfl, hcard, ⟨eSoc.trans (MulEquiv.funUnique (Fin 1) _)⟩, hfpr⟩
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have he1 : e = 1 := eq_one_of_isSimpleGroup_pi_fin he eSoc.symm.isSimpleGroup
      subst he1
      rw [pow_one] at hcard
      exact Or.inr ⟨f, hf, rfl, hcard, ⟨eSoc.trans (MulEquiv.funUnique (Fin 1) _)⟩, hfpr⟩

end CorollariesFromUnified

section Corollaries

/-- If a faithful $2$-pretransitive finite permutation group $(G, \Omega)$ contains an element
$x \in G$ of prime order $p$ with $\mathrm{fpr}(x) > 1 / \sqrt{p + 1}$, then
$\mathrm{Alt}(\Omega) \le \mathrm{im}(G \to \mathrm{Sym}(\Omega))$. -/
@[megatheorem_corollary]
theorem alternatingGroup_le_range_of_twoPretransitive_of_primeOrder_gt_invSqrt
    {G Ω : Type*} [Group G] [_root_.MulAction G Ω] [FaithfulSMul G Ω] [Fintype Ω] [DecidableEq Ω]
    (h2 : IsMultiplyPretransitive G Ω 2) {p : ℕ} (hp : p.Prime) {x : G} (hx : orderOf x = p)
    (hfpr : 1 / Real.sqrt ((p : ℝ) + 1) < fixedPointRatio G Ω x) :
    alternatingGroup Ω ≤ (toPermHom G Ω).range := by
  have : Finite G := Finite.of_injective (toPermHom G Ω) (fun _ _ h ↦ toPerm_injective h)
  have hprim : IsPreprimitive G Ω := isPreprimitive_of_is_two_pretransitive h2
  rcases burnessGuralnick_productAction hprim hp hx with hle | hprod
  · exact absurd hfpr (not_lt_of_ge hle)
  · exact alternatingGroup_le_range_of_twoPretransitive_of_isAltProductAction h2 hprod

/-- **Order-three almost simple primitive specialization**: if a finite faithful almost simple
preprimitive permutation group $(G, \Omega)$ contains an element $x \in G$ of order $3$ with
$\mathrm{fpr}(x) > 1 / 3$, then either $(G, \Omega)$ is an alternating subset action
`MulAction.IsAltSubsetAction G Ω` ($\mathrm{Alt}(M)$ or $\mathrm{Sym}(M)$ on $\ell$-subsets with
$1 \le \ell < M / 2$, $M \ge 5$), or $|\Omega| = 28$, $\mathrm{Soc}(G) \cong \mathrm{Sp}_6(2)$,
and $\mathrm{fpr}(x) = 5 / 14$ (the exceptional $(\mathrm{Sp}_6(2), \mathrm{O}_6^-(2))$ action
from Burness–Guralnick Table 1). -/
@[megatheorem_corollary]
theorem orderThree_almostSimple_primitive_of_oneThird_lt_fpr
    {G Ω : Type*} [Group G] [Finite G] [_root_.MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω]
    (has : Group.IsAlmostSimple G) (hprim : IsPreprimitive G Ω)
    {x : G} (hx : orderOf x = 3) (hfpr : (1 / 3 : ℝ) < fixedPointRatio G Ω x) :
    IsAltSubsetAction G Ω ∨
      (Nat.card Ω = 28 ∧
        Nonempty (Subgroup.socle G ≃* Matrix.symplecticGroup (Fin 3) (ZMod 2)) ∧
        fixedPointRatio G Ω x = 5 / 14) := by
  rcases burnessGuralnick_almostSimple_oddPrime_fpr has hprim (by decide) (le_refl 3) hx with
    hle | hsub | hexc
  · have hbad : (1 / 3 : ℝ) < 1 / ((3 : ℕ) : ℝ) := lt_of_lt_of_le hfpr hle
    norm_num at hbad
  · exact Or.inl hsub
  · rcases hexc with ⟨_, hcard, hsoc, hfpr_eq⟩ | ⟨f, hf, hp_eq, _⟩
    · exact Or.inr ⟨hcard, hsoc, hfpr_eq⟩
    · have hpow : 8 ≤ 2 ^ f := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hf)
      omega

/-- Two-pretransitive specialization of `orderThree_almostSimple_primitive_of_oneThird_lt_fpr`:
if $(G, \Omega)$ is $2$-pretransitive and contains an order-$3$ element $x$ with
$\mathrm{fpr}(x) > 1 / 3$, then either
$\mathrm{Alt}(\Omega) \le \mathrm{im}(G \to \mathrm{Sym}(\Omega))$ or $|\Omega| = 28$,
$\mathrm{Soc}(G) \cong \mathrm{Sp}_6(2)$, and $\mathrm{fpr}(x) = 5 / 14$. -/
@[megatheorem_corollary]
theorem orderThree_almostSimple_twoPretransitive_of_oneThird_lt_fpr
    {G Ω : Type*} [Group G] [_root_.MulAction G Ω] [FaithfulSMul G Ω] [Fintype Ω] [DecidableEq Ω]
    (has : Group.IsAlmostSimple G) (h2 : IsMultiplyPretransitive G Ω 2)
    {x : G} (hx : orderOf x = 3) (hfpr : (1 / 3 : ℝ) < fixedPointRatio G Ω x) :
    alternatingGroup Ω ≤ (toPermHom G Ω).range ∨
      (Nat.card Ω = 28 ∧
        Nonempty (Subgroup.socle G ≃* Matrix.symplecticGroup (Fin 3) (ZMod 2)) ∧
        fixedPointRatio G Ω x = 5 / 14) := by
  have : Finite G := Finite.of_injective (toPermHom G Ω) (fun _ _ h ↦ toPerm_injective h)
  have hprim : IsPreprimitive G Ω := isPreprimitive_of_is_two_pretransitive h2
  rcases orderThree_almostSimple_primitive_of_oneThird_lt_fpr has hprim hx hfpr with
    hsub | hexc
  · exact Or.inl (alternatingGroup_le_range_of_twoPretransitive_of_isAltSubsetAction h2 hsub)
  · exact Or.inr hexc

/-- If a finite faithful almost simple $2$-pretransitive permutation group $(G, \Omega)$ has an
element $x \in G$ of prime order $p \ge 5$ with $\mathrm{fpr}(x) \ge 1 / 3$, then
$\mathrm{Alt}(\Omega) \le \mathrm{im}(G \to \mathrm{Sym}(\Omega))$. -/
@[megatheorem_corollary]
theorem alternatingGroup_le_range_of_almostSimple_twoPretransitive_of_five_le
    {G Ω : Type*} [Group G] [_root_.MulAction G Ω] [FaithfulSMul G Ω] [Fintype Ω] [DecidableEq Ω]
    (has : Group.IsAlmostSimple G) (h2 : IsMultiplyPretransitive G Ω 2)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {x : G} (hx : orderOf x = p)
    (hfpr : (1 / 3 : ℝ) ≤ fixedPointRatio G Ω x) :
    alternatingGroup Ω ≤ (toPermHom G Ω).range := by
  have : Finite G := Finite.of_injective (toPermHom G Ω) (fun _ _ h ↦ toPerm_injective h)
  have hprim : IsPreprimitive G Ω := isPreprimitive_of_is_two_pretransitive h2
  rcases burnessGuralnick_almostSimple_oddPrime_fpr has hprim hp (by omega) hx with
    hle | hsub | hexc
  · have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hbad : (1 / 3 : ℝ) ≤ 1 / (p : ℝ) := le_trans hfpr hle
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 5) hp_real]
  · exact alternatingGroup_le_range_of_twoPretransitive_of_isAltSubsetAction h2 hsub
  · rcases hexc with ⟨hp3, _⟩ | ⟨f, hf, _, _, _, hfpr_eq⟩
    · omega
    · have hpow : 8 ≤ 2 ^ f := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hf)
      have hden : (9 : ℝ) ≤ (((2 ^ f + 1 : ℕ) : ℝ)) := by
        exact_mod_cast (by omega : 9 ≤ 2 ^ f + 1)
      have hdiv : 2 / (((2 ^ f + 1 : ℕ) : ℝ)) ≤ 2 / 9 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      rw [hfpr_eq] at hfpr
      linarith

/-- Specialization to primes $p \in \{5, 7\}$ and fixed-point ratio $1 / 3$: if a finite
faithful almost simple $2$-pretransitive permutation group $(G, \Omega)$ contains an element
$x \in G$ of order $p \in \{5, 7\}$ with $\mathrm{fpr}(x) = 1 / 3$, then
$\mathrm{Alt}(\Omega) \le \mathrm{im}(G \to \mathrm{Sym}(\Omega))$. -/
@[megatheorem_corollary]
theorem alternatingGroup_le_range_of_almostSimple_twoPretransitive_order_five_or_seven
    {G Ω : Type*} [Group G] [_root_.MulAction G Ω] [FaithfulSMul G Ω] [Fintype Ω] [DecidableEq Ω]
    (has : Group.IsAlmostSimple G) (h2 : IsMultiplyPretransitive G Ω 2)
    {p : ℕ} (hp : p = 5 ∨ p = 7) {x : G} (hx : orderOf x = p)
    (hfpr : fixedPointRatio G Ω x = 1 / 3) :
    alternatingGroup Ω ≤ (toPermHom G Ω).range := by
  rcases hp with rfl | rfl
  · exact alternatingGroup_le_range_of_almostSimple_twoPretransitive_of_five_le
      has h2 (by decide) (le_refl 5) hx hfpr.ge
  · exact alternatingGroup_le_range_of_almostSimple_twoPretransitive_of_five_le
      has h2 (by decide) (by decide) hx hfpr.ge

end Corollaries

section UnmarkedWitnesses

private def finFiveThreeCyclePerm : Equiv.Perm (Fin 5) :=
  Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2

private lemma finFiveThreeCyclePerm_mem_alt :
    finFiveThreeCyclePerm ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide

private lemma finFiveThreeCycle_pow_three :
    (⟨finFiveThreeCyclePerm, finFiveThreeCyclePerm_mem_alt⟩ : alternatingGroup (Fin 5)) ^ 3 =
      1 := by
  decide

private lemma finFiveThreeCycle_ne_one :
    (⟨finFiveThreeCyclePerm, finFiveThreeCyclePerm_mem_alt⟩ : alternatingGroup (Fin 5)) ≠ 1 := by
  decide

private lemma finFiveThreeCycle_card_fixedBy :
    Nat.card (fixedBy (Fin 5)
      (⟨finFiveThreeCyclePerm, finFiveThreeCyclePerm_mem_alt⟩ : alternatingGroup (Fin 5))) =
      2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- **Unmarked base-case witness** under standard Lean axioms: `alternatingGroup (Fin 5)` acting
naturally on `Fin 5` is preprimitive, $2$-pretransitive, almost simple, an alternating subset
action, and an alternating product action, and the $3$-cycle $(0\,1\,2)$ has order $3$ with
fixed-point ratio $2 / 5 > 1 / 3$. -/
theorem burnessGuralnick_baseCase_alternating_finFive :
    IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) ∧
      IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) 2 ∧
      Group.IsAlmostSimple (alternatingGroup (Fin 5)) ∧
      IsAltSubsetAction (alternatingGroup (Fin 5)) (Fin 5) ∧
      IsAltProductAction (alternatingGroup (Fin 5)) (Fin 5) ∧
      ∃ x : alternatingGroup (Fin 5), orderOf x = 3 ∧
        fixedPointRatio (alternatingGroup (Fin 5)) (Fin 5) x = 2 / 5 ∧
        (1 / 3 : ℝ) < fixedPointRatio (alternatingGroup (Fin 5)) (Fin 5) x := by
  have hprim : IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) :=
    alternatingGroup.isPreprimitive_of_three_le_card (α := Fin 5) (by rw [Nat.card_fin]; decide)
  have h3 : IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) (Nat.card (Fin 5) - 2) :=
    alternatingGroup.isMultiplyPretransitive (Fin 5)
  have h2 : IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) 2 := by
    rw [Nat.card_fin] at h3
    exact isMultiplyPretransitive_of_le (m := 2) (n := 3) (by decide) (by simp)
  have has : Group.IsAlmostSimple (alternatingGroup (Fin 5)) := inferInstance
  let eSing : Fin 5 ≃ Set.powersetCard (Fin 5) 1 :=
    Equiv.ofBijective
      (Set.powersetCard.mulActionHom_singleton (alternatingGroup (Fin 5)) (Fin 5))
      (Set.powersetCard.mulActionHom_singleton_bijective (alternatingGroup (Fin 5)) (Fin 5))
  have hIsoSing : IsPermActionEquiv (alternatingGroup (Fin 5)) (Fin 5)
      (alternatingGroup (Fin 5)) (Set.powersetCard (Fin 5) 1) :=
    ⟨MulEquiv.refl _, eSing, fun k a ↦
      (Set.powersetCard.mulActionHom_singleton (alternatingGroup (Fin 5)) (Fin 5)).map_smul' k a⟩
  have hsub : IsAltSubsetAction (alternatingGroup (Fin 5)) (Fin 5) :=
    (isAltSubsetAction_iff _ _).mpr
      ⟨5, 1, le_rfl, by decide, le_rfl, alternatingGroup (Fin 5), le_rfl, hIsoSing⟩
  have hprod : IsAltProductAction (alternatingGroup (Fin 5)) (Fin 5) := hsub.isAltProductAction
  refine ⟨hprim, h2, has, hsub, hprod, ⟨finFiveThreeCyclePerm, finFiveThreeCyclePerm_mem_alt⟩,
    orderOf_eq_prime finFiveThreeCycle_pow_three finFiveThreeCycle_ne_one, ?_, ?_⟩
  · rw [fixedPointRatio_def, finFiveThreeCycle_card_fixedBy, Nat.card_fin]
    norm_num
  · rw [fixedPointRatio_def, finFiveThreeCycle_card_fixedBy, Nat.card_fin]
    norm_num

private abbrev S2WrS3 : Type := TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3)

private def s2WrS3Block : Set (Fin 3 × Fin 2) := {p | p.1 = 0}

private lemma s2WrS3_isBlock : IsBlock S2WrS3 s2WrS3Block := by
  rw [isBlock_iff_smul_eq_of_mem]
  intro w a ha hwa
  have ha0 : a.1 = 0 := ha
  have hwa0 : w.right 0 = 0 := by
    change (w • a).1 = 0 at hwa
    rwa [TauCeti.WreathProduct.imprimitive_smul, ha0] at hwa
  ext b
  constructor
  · rintro ⟨a', ha', rfl⟩
    change (w • a').1 = 0
    have ha'0 : a'.1 = 0 := ha'
    rw [TauCeti.WreathProduct.imprimitive_smul, ha'0, hwa0]
  · intro hb
    have hb0 : b.1 = 0 := hb
    refine ⟨w⁻¹ • b, ?_, smul_inv_smul w b⟩
    change (w⁻¹ • b).1 = 0
    rw [TauCeti.WreathProduct.imprimitive_smul, hb0]
    exact Equiv.Perm.inv_eq_iff_eq.mpr hwa0.symm

private lemma s2WrS3_not_isTrivialBlock : ¬ IsTrivialBlock s2WrS3Block := by
  rintro (hsub | huniv)
  · have ha : ((0 : Fin 3), (0 : Fin 2)) ∈ s2WrS3Block := rfl
    have hb : ((0 : Fin 3), (1 : Fin 2)) ∈ s2WrS3Block := rfl
    have h01 := hsub ha hb
    exact absurd (congrArg Prod.snd h01) (by decide)
  · have h10 : ((1 : Fin 3), (0 : Fin 2)) ∈ s2WrS3Block := huniv ▸ Set.mem_univ _
    change (1 : Fin 3) = 0 at h10
    exact absurd h10 (by decide)

private def s2WrS3BlockSwap : S2WrS3 :=
  SemidirectProduct.inl (Pi.mulSingle (0 : Fin 3) (Equiv.swap (0 : Fin 2) 1))

private lemma s2WrS3BlockSwap_sq : s2WrS3BlockSwap ^ 2 = 1 := by
  rw [s2WrS3BlockSwap, ← map_pow]
  convert map_one (SemidirectProduct.inl : (Fin 3 → Equiv.Perm (Fin 2)) →* S2WrS3)
  ext i j
  simp only [Pi.pow_apply, Pi.one_apply, Equiv.Perm.one_apply]
  by_cases hi : i = 0
  · subst hi; simp [Pi.mulSingle_eq_same, pow_two]
  · simp [Pi.mulSingle_eq_of_ne hi]

private lemma s2WrS3BlockSwap_ne_one : s2WrS3BlockSwap ≠ 1 := by
  intro h
  have h0 : (s2WrS3BlockSwap.left (0 : Fin 3)) (0 : Fin 2) = (1 : Fin 2) := by
    simp [s2WrS3BlockSwap, Pi.mulSingle_eq_same]
  have h1 : ((1 : S2WrS3).left (0 : Fin 3)) (0 : Fin 2) = (0 : Fin 2) := rfl
  rw [h, h1] at h0
  exact absurd h0 (by decide)

private lemma s2WrS3BlockSwap_card_fixedBy :
    Nat.card (fixedBy (Fin 3 × Fin 2) s2WrS3BlockSwap) = 4 := by
  have heq : fixedBy (Fin 3 × Fin 2) s2WrS3BlockSwap =
      {p : Fin 3 × Fin 2 | p.1 ≠ 0} := by
    ext ⟨i, j⟩
    simp only [mem_fixedBy, s2WrS3BlockSwap, TauCeti.WreathProduct.imprimitive_smul,
      SemidirectProduct.right_inl, SemidirectProduct.left_inl, Equiv.Perm.one_apply,
      Set.mem_ofPred_eq]
    by_cases hi : i = 0
    · subst hi
      simp only [Pi.mulSingle_eq_same, Equiv.Perm.smul_def, Prod.mk.injEq, true_and, ne_eq,
        not_true_eq_false, iff_false]
      fin_cases j <;> decide
    · simp [hi]
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- **Unmarked sharpness counterexample (preprimitivity hypothesis)** under standard Lean axioms:
the wreath product `W = Perm (Fin 2) ≀ Perm (Fin 3)` acting imprimitively on `Fin 3 × Fin 2` is
transitive and faithful, yet fails preprimitivity (`¬ IsPreprimitive W (Fin 3 × Fin 2)`), fails
`IsAltProductAction W (Fin 3 × Fin 2)`, and admits an involution `x` of prime order $2$ with
$\mathrm{fpr}(x) = 2 / 3 > 1 / \sqrt{2 + 1}$. Thus preprimitivity in
`burnessGuralnick_productAction` cannot be weakened to transitivity. -/
theorem burnessGuralnick_sharpness_imprimitive_s2_wr_s3 :
    IsPretransitive (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3)) (Fin 3 × Fin 2) ∧
      FaithfulSMul (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3)) (Fin 3 × Fin 2) ∧
      ¬ IsPreprimitive (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3)) (Fin 3 × Fin 2) ∧
      ¬ IsAltProductAction (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3)) (Fin 3 × Fin 2) ∧
      ∃ x : TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3), orderOf x = 2 ∧
        fixedPointRatio (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3)) (Fin 3 × Fin 2) x =
          2 / 3 ∧
        1 / Real.sqrt ((2 : ℝ) + 1) <
          fixedPointRatio (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3)) (Fin 3 × Fin 2)
            x := by
  refine ⟨?_, inferInstance, ?_, ?_, s2WrS3BlockSwap, ?_, ?_, ?_⟩
  · refine ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_⟩
    refine ⟨⟨fun _ ↦ Equiv.swap j₁ j₂, Equiv.swap i₁ i₂⟩, ?_⟩
    rw [TauCeti.WreathProduct.imprimitive_smul]
    simp
  · intro hprim
    exact s2WrS3_not_isTrivialBlock (hprim.isTrivialBlock_of_isBlock s2WrS3_isBlock)
  · intro hprod
    rw [isAltProductAction_iff] at hprod
    rcases hprod with ⟨M, e, _, he, _, _, hM, K, hBase, hIso⟩
    let i₀ : Fin e := ⟨0, he⟩
    let f : alternatingGroup (Fin M) → K := fun a ↦
      ⟨SemidirectProduct.inl (Pi.mulSingle i₀ a.val), hBase i₀ a.val a.property⟩
    have hf : Function.Injective f := by
      intro a b hab
      have h1 : (SemidirectProduct.inl (Pi.mulSingle i₀ a.val) :
          TauCeti.WreathProduct (Equiv.Perm (Fin M)) (Fin e)) =
          SemidirectProduct.inl (Pi.mulSingle i₀ b.val) := congrArg Subtype.val hab
      have h2 := congrArg (fun w ↦ w.left i₀) h1
      simp only [SemidirectProduct.left_inl, Pi.mulSingle_eq_same] at h2
      exact Subtype.ext h2
    obtain ⟨φ, _, _⟩ := hIso
    have hfinW : Finite S2WrS3 := Finite.of_injective
      (fun w : S2WrS3 ↦ (w.left, w.right))
      (fun _ _ h ↦ SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have : Finite K := Finite.of_equiv S2WrS3 φ.toEquiv
    have hcard_le : Nat.card (alternatingGroup (Fin M)) ≤ Nat.card K :=
      Nat.card_le_card_of_injective f hf
    have hcard_K : Nat.card K = 48 := by
      rw [← Nat.card_congr φ.toEquiv, TauCeti.WreathProduct.card, Nat.card_perm, Nat.card_fin,
        Nat.card_fin]
      decide
    have hNontriv : Nontrivial (Fin M) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hcard_alt : 60 ≤ Nat.card (alternatingGroup (Fin M)) := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      have hfact : 120 ≤ M.factorial := Nat.factorial_le hM
      omega
    omega
  · exact orderOf_eq_prime s2WrS3BlockSwap_sq s2WrS3BlockSwap_ne_one
  · rw [fixedPointRatio_def, s2WrS3BlockSwap_card_fixedBy, Nat.card_prod, Nat.card_fin,
      Nat.card_fin]
    norm_num
  · rw [fixedPointRatio_def, s2WrS3BlockSwap_card_fixedBy, Nat.card_prod, Nat.card_fin,
      Nat.card_fin]
    have hsq : (3 / 2 : ℝ) < Real.sqrt ((2 : ℝ) + 1) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    norm_num at *
    linarith

private abbrev S7WrS2 : Type := TauCeti.WreathProduct (Equiv.Perm (Fin 7)) (Fin 2)

private lemma fin_two_other_ne {i : Fin 2} : 1 - i ≠ i := by
  fin_cases i <;> decide

private lemma fin_two_eq_or_eq {i j : Fin 2} (h : j ≠ i) : j = 1 - i := by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma s7WrS2_fiber_subset_block {B : Set (Fin 2 → Fin 7)} (hB : IsBlock S7WrS2 B)
    {u v : Fin 2 → Fin 7} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) {i : Fin 2}
    (heq : u (1 - i) = v (1 - i)) :
    ∀ y : Fin 2 → Fin 7, y (1 - i) = u (1 - i) → y ∈ B := by
  open scoped Pointwise in
  intro y hy
  by_cases hyu : y = u
  · rwa [hyu]
  by_cases hyv : y = v
  · rwa [hyv]
  have hvi_ui : v i ≠ u i := by
    intro h
    apply huv
    funext k
    by_cases hki : k = i
    · subst hki; exact h.symm
    · have hk := fin_two_eq_or_eq hki
      subst hk; exact heq
  have hyi_ui : y i ≠ u i := by
    intro h
    apply hyu
    funext k
    by_cases hki : k = i
    · subst hki; exact h
    · have hk := fin_two_eq_or_eq hki
      subst hk; exact hy
  let g : S7WrS2 := SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap (v i) (y i)))
  have hgu : g • u = u := by
    funext k
    rw [TauCeti.WreathProduct.product_inl_smul]
    by_cases hki : k = i
    · subst hki
      simp only [Pi.mulSingle_eq_same, Equiv.Perm.smul_def]
      exact Equiv.swap_apply_of_ne_of_ne hvi_ui.symm hyi_ui.symm
    · simp [Pi.mulSingle_eq_of_ne hki]
  have hgu_mem : g • u ∈ B := hgu.symm ▸ hu
  have hgB : g • B = B := (isBlock_iff_smul_eq_of_mem.mp hB) hu hgu_mem
  have hgv : g • v = y := by
    funext k
    rw [TauCeti.WreathProduct.product_inl_smul]
    by_cases hki : k = i
    · subst hki
      simp only [Pi.mulSingle_eq_same, Equiv.Perm.smul_def, Equiv.swap_apply_left]
    · have hk := fin_two_eq_or_eq hki
      subst hk
      simp [Pi.mulSingle_eq_of_ne hki, hy, heq]
  rw [← hgB, ← hgv]
  exact Set.smul_mem_smul_set hv

private lemma s7WrS2_univ_of_fiber {B : Set (Fin 2 → Fin 7)} (hB : IsBlock S7WrS2 B)
    {u : Fin 2 → Fin 7} {i : Fin 2}
    (hfiber : ∀ y : Fin 2 → Fin 7, y (1 - i) = u (1 - i) → y ∈ B) :
    B = Set.univ := by
  open scoped Pointwise in
  ext x
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  let c₀ : Fin 2 → Fin 7 := fun _ ↦ u (1 - i)
  have hc₀ : c₀ ∈ B := hfiber c₀ rfl
  let d : Fin 2 → Fin 7 := fun k ↦ if k = i then x i else u (1 - i)
  have hd : d ∈ B := hfiber d (by
    dsimp [d]
    split_ifs with h
    · exact absurd h fin_two_other_ne
    · rfl)
  let τ : S7WrS2 := SemidirectProduct.inr (Equiv.swap (0 : Fin 2) 1)
  have hτc₀ : τ • c₀ = c₀ := by
    funext k
    rw [TauCeti.WreathProduct.product_smul]
    simp only [τ, SemidirectProduct.left_inr, Pi.one_apply, one_smul, c₀]
  have hτc₀_mem : τ • c₀ ∈ B := hτc₀.symm ▸ hc₀
  have hτB : τ • B = B := (isBlock_iff_smul_eq_of_mem.mp hB) hc₀ hτc₀_mem
  have hother : ∀ w : Fin 2 → Fin 7, w i = u (1 - i) → w ∈ B := by
    intro w hw
    have hτw_mem : τ • w ∈ B := by
      apply hfiber (τ • w)
      rw [TauCeti.WreathProduct.product_smul]
      simp only [τ, SemidirectProduct.left_inr, SemidirectProduct.right_inr, Pi.one_apply,
        Equiv.Perm.smul_def, Equiv.Perm.one_apply, Equiv.swap_inv]
      have hsw : Equiv.swap (0 : Fin 2) 1 (1 - i) = i := by
        fin_cases i <;> decide
      rwa [hsw]
    have hττ : τ • (τ • w) = w := by
      funext k
      rw [TauCeti.WreathProduct.product_smul, TauCeti.WreathProduct.product_smul]
      simp [τ]
    rw [← hττ, ← hτB]
    exact Set.smul_mem_smul_set hτw_mem
  let g : S7WrS2 :=
    SemidirectProduct.inl (Pi.mulSingle (1 - i) (Equiv.swap (u (1 - i)) (x (1 - i))))
  have hgc₀ : g • c₀ ∈ B := by
    apply hother (g • c₀)
    rw [TauCeti.WreathProduct.product_inl_smul]
    simp [Pi.mulSingle_eq_of_ne (Ne.symm (fin_two_other_ne (i := i))), c₀]
  have hgB : g • B = B := (isBlock_iff_smul_eq_of_mem.mp hB) hc₀ hgc₀
  have hgd : g • d = x := by
    funext k
    rw [TauCeti.WreathProduct.product_inl_smul]
    by_cases hki : k = i
    · subst hki
      simp [Pi.mulSingle_eq_of_ne (Ne.symm (fin_two_other_ne (i := k))), d]
    · have hk := fin_two_eq_or_eq hki
      subst hk
      simp [Pi.mulSingle_eq_same, d, fin_two_other_ne (i := i)]
  rw [← hgB, ← hgd]
  exact Set.smul_mem_smul_set hd

private lemma s7WrS2_isPreprimitive : IsPreprimitive S7WrS2 (Fin 2 → Fin 7) := by
  open scoped Pointwise in
  have htrans : IsPretransitive S7WrS2 (Fin 2 → Fin 7) := ⟨fun a b ↦ by
    refine ⟨SemidirectProduct.inl (fun i ↦ Equiv.swap (a i) (b i)), ?_⟩
    funext i
    rw [TauCeti.WreathProduct.product_inl_smul]
    simp⟩
  refine { toIsPretransitive := htrans, isTrivialBlock_of_isBlock := fun {B} hB ↦ ?_ }
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · right
    rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨a, ha, b, hb, hab⟩ := hsub
    by_cases h1 : a 1 = b 1
    · exact s7WrS2_univ_of_fiber hB (s7WrS2_fiber_subset_block hB ha hb hab (i := 0) h1)
    · by_cases h0 : a 0 = b 0
      · exact s7WrS2_univ_of_fiber hB (s7WrS2_fiber_subset_block hB ha hb hab (i := 1) h0)
      · have hv_ex : ∃ v : Fin 7, v ≠ a 0 ∧ v ≠ b 0 := by
          by_contra hno
          push Not at hno
          have hsub3 : (Finset.univ : Finset (Fin 7)) ⊆ {a 0, b 0} := by
            intro v _
            rw [Finset.mem_insert, Finset.mem_singleton]
            by_cases hva0 : v = a 0
            · exact Or.inl hva0
            · exact Or.inr (hno v hva0)
          have hle := Finset.card_le_card hsub3
          have h2le : ({a 0, b 0} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_fin] at hle
          omega
        obtain ⟨v, hva, hvb⟩ := hv_ex
        let σ : S7WrS2 := SemidirectProduct.inl (Pi.mulSingle (0 : Fin 2) (Equiv.swap (a 0) v))
        have hσb : σ • b = b := by
          funext k
          rw [TauCeti.WreathProduct.product_inl_smul]
          fin_cases k
          · simp only [Fin.zero_eta, Fin.isValue, Pi.mulSingle_eq_same, Equiv.Perm.smul_def]
            exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h0) hvb.symm
          · simp
        have hσb_mem : σ • b ∈ B := hσb.symm ▸ hb
        have hσB : σ • B = B := (isBlock_iff_smul_eq_of_mem.mp hB) hb hσb_mem
        have ha' : σ • a ∈ B := hσB ▸ Set.smul_mem_smul_set ha
        have ha'_ne : a ≠ σ • a := by
          intro h
          have h0' := congrFun h 0
          rw [TauCeti.WreathProduct.product_inl_smul] at h0'
          simp only [Pi.mulSingle_eq_same, Equiv.Perm.smul_def, Equiv.swap_apply_left] at h0'
          exact hva h0'.symm
        have ha'1 : a 1 = (σ • a) 1 := by
          rw [TauCeti.WreathProduct.product_inl_smul]
          simp
        exact s7WrS2_univ_of_fiber hB
          (s7WrS2_fiber_subset_block hB ha ha' ha'_ne (i := 0) ha'1)

private lemma s7WrS2_not_isAlmostSimple : ¬ Group.IsAlmostSimple S7WrS2 := by
  intro has
  obtain ⟨S, hS⟩ := has.exists_isAlmostSimpleSocle
  have : S.Normal := hS.normal
  have : Group.IsNonabelianSimple S := hS.isNonabelianSimple
  have hS_right : ∀ s ∈ S, s.right = 1 := by
    let φ : S →* Equiv.Perm (Fin 2) := SemidirectProduct.rightHom.comp S.subtype
    have hker_le : φ.ker = ⊤ ∨ φ.ker = ⊥ :=
      hS.isNonabelianSimple.eq_bot_or_eq_top_of_normal φ.ker |>.symm
    rcases hker_le with htop | hbot
    · intro s hs
      have hs' : (⟨s, hs⟩ : S) ∈ φ.ker := htop ▸ Subgroup.mem_top _
      exact hs'
    · exfalso
      have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
      have hcomm2 : ∀ a b : Equiv.Perm (Fin 2), a * b = b * a := by
        intro a b; fin_cases a <;> fin_cases b <;> decide
      have hcommS : IsMulCommutative S := ⟨⟨fun a b ↦ hinj (by
        simp only [map_mul]
        exact hcomm2 _ _)⟩⟩
      exact hS.isNonabelianSimple.not_isMulCommutative hcommS
  let N₀ : Subgroup S7WrS2 :=
    { carrier := {w | w.right = 1 ∧ w.left 1 = 1}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.1, ha.2, hb.2]⟩
      inv_mem' := fun {a} ha ↦ ⟨by simp [ha.1], by
        simp [TauCeti.PermutationWreathProduct.inv_left, ha.1, ha.2]⟩ }
  let N₀S : Subgroup S := N₀.subgroupOf S
  have hN₀S_norm : N₀S.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    change (g.val * n.val * g.val⁻¹) ∈ N₀
    have hg1 : g.val.right = 1 := hS_right g.val g.property
    have hn1 : n.val.right = 1 := hn.1
    have hn_l : n.val.left 1 = 1 := hn.2
    refine ⟨by simp [hg1, hn1], ?_⟩
    simp [TauCeti.PermutationWreathProduct.inv_left, hg1, hn1, hn_l]
  rcases hS.isNonabelianSimple.eq_bot_or_eq_top_of_normal N₀S with hbot | htop
  · let m₀ : S7WrS2 := SemidirectProduct.inl (Pi.mulSingle (0 : Fin 2) (Equiv.swap (0 : Fin 7) 1))
    have hm₀_mem : m₀ ∈ N₀ := ⟨rfl, by simp [m₀]⟩
    have hm₀_cent : m₀ ∈ Subgroup.centralizer (S : Set S7WrS2) := by
      rw [Subgroup.mem_centralizer_iff]
      intro s hs
      have hcommS : s * m₀ * s⁻¹ * m₀⁻¹ ∈ S := by
        have hconj : m₀ * s⁻¹ * m₀⁻¹ ∈ S := hS.normal.conj_mem s⁻¹ (S.inv_mem hs) m₀
        simpa only [mul_assoc] using S.mul_mem hs hconj
      have hcommN : s * m₀ * s⁻¹ * m₀⁻¹ ∈ N₀ := by
        refine N₀.mul_mem ⟨by simp [hS_right s hs, hm₀_mem.1], ?_⟩ (N₀.inv_mem hm₀_mem)
        simp [TauCeti.PermutationWreathProduct.inv_left, hS_right s hs, hm₀_mem.1, hm₀_mem.2]
      have hmem_bot : (⟨s * m₀ * s⁻¹ * m₀⁻¹, hcommS⟩ : S) ∈ (⊥ : Subgroup S) := by
        rw [← hbot]
        exact hcommN
      have heq1 : s * m₀ * s⁻¹ * m₀⁻¹ = 1 := congrArg Subtype.val (Subgroup.mem_bot.mp hmem_bot)
      have heq2 : s * m₀ * s⁻¹ = m₀ := eq_of_mul_inv_eq_one heq1
      exact mul_inv_eq_iff_eq_mul.mp heq2
    rw [hS.centralizer_eq_bot, Subgroup.mem_bot] at hm₀_cent
    have h0 : (m₀.left (0 : Fin 2)) (0 : Fin 7) = (1 : Fin 7) := by
      simp [m₀, Pi.mulSingle_eq_same]
    have h1 : ((1 : S7WrS2).left (0 : Fin 2)) (0 : Fin 7) = (0 : Fin 7) := rfl
    rw [hm₀_cent, h1] at h0
    exact absurd h0 (by decide)
  · let m₁ : S7WrS2 := SemidirectProduct.inl (Pi.mulSingle (1 : Fin 2) (Equiv.swap (0 : Fin 7) 1))
    have hm₁_cent : m₁ ∈ Subgroup.centralizer (S : Set S7WrS2) := by
      rw [Subgroup.mem_centralizer_iff]
      intro s hs
      have hs_N₀ : s ∈ N₀ := by
        have hmem : (⟨s, hs⟩ : S) ∈ N₀S := htop ▸ Subgroup.mem_top _
        exact hmem
      have hs_r : s.right = 1 := hs_N₀.1
      have hs_l1 : s.left 1 = 1 := hs_N₀.2
      apply SemidirectProduct.ext
      · ext k x
        fin_cases k
        · simp [m₁, hs_r]
        · simp [m₁, hs_r, hs_l1]
      · simp [m₁, hs_r]
    rw [hS.centralizer_eq_bot, Subgroup.mem_bot] at hm₁_cent
    have h0 : (m₁.left (1 : Fin 2)) (0 : Fin 7) = (1 : Fin 7) := by
      simp [m₁, Pi.mulSingle_eq_same]
    have h1 : ((1 : S7WrS2).left (1 : Fin 2)) (0 : Fin 7) = (0 : Fin 7) := rfl
    rw [hm₁_cent, h1] at h0
    exact absurd h0 (by decide)

private lemma nat_choose_two_le_of_le_of_two_mul_lt {M ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h2 : 2 * ℓ < M) :
    M.choose 2 ≤ M.choose ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk2 : 2 * k < M := by omega
    have hhalf : k < M / 2 := by omega
    exact (ih hk2).trans (Nat.choose_le_succ_of_lt_half_left hhalf)

private lemma s7WrS2_not_isAltSubsetAction : ¬ IsAltSubsetAction S7WrS2 (Fin 2 → Fin 7) := by
  intro hsub
  rw [isAltSubsetAction_iff] at hsub
  rcases hsub with ⟨M, ℓ, hℓ, h2ℓ, hM, K, hAltK, hIso⟩
  have hcard : M.choose ℓ = 49 := by
    have h1 := hIso.natCard_carrier_eq
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, Set.powersetCard.card, Nat.card_fin] at h1
    omega
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    rw [Nat.choose_one_right] at hcard
    subst hcard
    obtain ⟨φ, _, _⟩ := hIso
    have hfinW : Finite S7WrS2 := Finite.of_injective
      (fun w : S7WrS2 ↦ (w.left, w.right))
      (fun _ _ h ↦ SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have : Finite K := Finite.of_equiv S7WrS2 φ.toEquiv
    let f : alternatingGroup (Fin 49) → K := fun a ↦ ⟨a.val, hAltK a.property⟩
    have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : K → _) h)
    have hle : Nat.card (alternatingGroup (Fin 49)) ≤ Nat.card K :=
      Nat.card_le_card_of_injective f hf
    have hcard_K : Nat.card K = 50803200 := by
      rw [← Nat.card_congr φ.toEquiv, TauCeti.WreathProduct.card, Nat.card_perm, Nat.card_fin,
        Nat.card_fin]
      decide
    have hcard_alt : 239500800 ≤ Nat.card (alternatingGroup (Fin 49)) := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      have hfact : Nat.factorial 12 ≤ Nat.factorial 49 := Nat.factorial_le (by decide)
      have h12 : Nat.factorial 12 = 479001600 := by decide
      omega
    omega
  · have hℓ2 : 2 ≤ ℓ := by omega
    by_cases hM11 : 11 ≤ M
    · have h11 : 55 ≤ M.choose 2 := by
        have hmono := Nat.choose_le_choose 2 hM11
        have hval : (11 : ℕ).choose 2 = 55 := by decide
        omega
      have h2ℓ_le := nat_choose_two_le_of_le_of_two_mul_lt hℓ2 h2ℓ
      omega
    · have hsmall : ∀ m ∈ Finset.Icc 5 10, ∀ k ∈ Finset.Icc 2 4, 2 * k < m → m.choose k ≠ 49 := by
        decide
      have hk4 : ℓ ≤ 4 := by omega
      exact hsmall M (Finset.mem_Icc.mpr ⟨hM, by omega⟩) ℓ (Finset.mem_Icc.mpr ⟨hℓ2, hk4⟩) h2ℓ
        hcard

private def s7WrS2OrderThree : S7WrS2 :=
  SemidirectProduct.inl (Pi.mulSingle (0 : Fin 2) (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 1 2))

private lemma s7WrS2OrderThree_cube : s7WrS2OrderThree ^ 3 = 1 := by
  rw [s7WrS2OrderThree, ← map_pow]
  convert map_one (SemidirectProduct.inl : (Fin 2 → Equiv.Perm (Fin 7)) →* S7WrS2)
  ext i x
  simp only [Pi.pow_apply, Pi.one_apply, Equiv.Perm.one_apply]
  by_cases hi : i = 0
  · subst hi
    rw [Pi.mulSingle_eq_same]
    fin_cases x <;> decide
  · simp [hi]

private lemma s7WrS2OrderThree_ne_one : s7WrS2OrderThree ≠ 1 := by
  intro h
  have h0 : (s7WrS2OrderThree.left (0 : Fin 2)) (0 : Fin 7) = (1 : Fin 7) := by
    simp only [s7WrS2OrderThree, SemidirectProduct.left_inl, Pi.mulSingle_eq_same]
    decide
  have h1 : ((1 : S7WrS2).left (0 : Fin 2)) (0 : Fin 7) = (0 : Fin 7) := rfl
  rw [h, h1] at h0
  exact absurd h0 (by decide)

private lemma s7WrS2OrderThree_card_fixedBy :
    Nat.card (fixedBy (Fin 2 → Fin 7) s7WrS2OrderThree) = 28 := by
  have heq : fixedBy (Fin 2 → Fin 7) s7WrS2OrderThree =
      {f : Fin 2 → Fin 7 |
        (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 7)) (f 0) = f 0} := by
    ext f
    simp only [mem_fixedBy, s7WrS2OrderThree, TauCeti.WreathProduct.product_inl_smul,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      have h0 := congrFun h 0
      simpa only [Pi.mulSingle_eq_same, Equiv.Perm.smul_def] using h0
    · intro h
      funext k
      fin_cases k
      · simpa only [Fin.zero_eta, Fin.isValue, Pi.mulSingle_eq_same, Equiv.Perm.smul_def] using h
      · simp
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- **Unmarked sharpness counterexample (almost-simple hypothesis)** under standard Lean axioms:
the wreath product `W = Perm (Fin 7) ≀ Perm (Fin 2)` acting in product action on `Fin 2 → Fin 7`
is preprimitive and faithful, yet fails `Group.IsAlmostSimple`, fails `IsAltSubsetAction`, and
admits an element `x` of order $3$ with $\mathrm{fpr}(x) = 4 / 7 > 1 / 3$ while
`¬ IsBGTableOneOddException W (Fin 2 → Fin 7) x 3`. Thus `Group.IsAlmostSimple` in
`burnessGuralnick_almostSimple_oddPrime_fpr` cannot be omitted. -/
theorem burnessGuralnick_sharpness_nonAlmostSimple_s7_wr_s2 :
    IsPreprimitive (TauCeti.WreathProduct (Equiv.Perm (Fin 7)) (Fin 2)) (Fin 2 → Fin 7) ∧
      FaithfulSMul (TauCeti.WreathProduct (Equiv.Perm (Fin 7)) (Fin 2)) (Fin 2 → Fin 7) ∧
      ¬ Group.IsAlmostSimple (TauCeti.WreathProduct (Equiv.Perm (Fin 7)) (Fin 2)) ∧
      ¬ IsAltSubsetAction (TauCeti.WreathProduct (Equiv.Perm (Fin 7)) (Fin 2)) (Fin 2 → Fin 7) ∧
      ∃ x : TauCeti.WreathProduct (Equiv.Perm (Fin 7)) (Fin 2), orderOf x = 3 ∧
        fixedPointRatio (TauCeti.WreathProduct (Equiv.Perm (Fin 7)) (Fin 2)) (Fin 2 → Fin 7) x =
          4 / 7 ∧
        (1 / 3 : ℝ) <
          fixedPointRatio (TauCeti.WreathProduct (Equiv.Perm (Fin 7)) (Fin 2)) (Fin 2 → Fin 7)
            x ∧
        ¬ IsBGTableOneOddException
          (TauCeti.WreathProduct (Equiv.Perm (Fin 7)) (Fin 2)) (Fin 2 → Fin 7) x 3 := by
  refine ⟨s7WrS2_isPreprimitive, inferInstance, s7WrS2_not_isAlmostSimple,
    s7WrS2_not_isAltSubsetAction, s7WrS2OrderThree,
    orderOf_eq_prime s7WrS2OrderThree_cube s7WrS2OrderThree_ne_one, ?_, ?_, ?_⟩
  · rw [fixedPointRatio_def, s7WrS2OrderThree_card_fixedBy, Nat.card_fun, Nat.card_fin,
      Nat.card_fin]
    norm_num
  · rw [fixedPointRatio_def, s7WrS2OrderThree_card_fixedBy, Nat.card_fun, Nat.card_fin,
      Nat.card_fin]
    norm_num
  · rintro (⟨_, hcard, _⟩ | ⟨f, hf, hp_eq, _⟩)
    · rw [Nat.card_fun, Nat.card_fin, Nat.card_fin] at hcard
      norm_num at hcard
    · have hpow : 8 ≤ 2 ^ f := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hf)
      omega

end UnmarkedWitnesses

end MulAction

end PaperLib
