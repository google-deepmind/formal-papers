module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.Envelope
public import PaperLib.GroupTheory.AsymptoticRigidity.Defs

/-!
# Ruzsa Triangle Inequality, Small Tripling, and Recovery of Gromov's Theorem

Under standard Lean axioms, additive-combinatorial and descent foundations for
Breuillard–Green–Tao and Gromov's
polynomial growth theorem: the noncommutative Ruzsa triangle inequality
(`Finset.card_mul_inv_mul_le`, `Group.ncard_mul_inv_mul_le`), Tao's small-tripling reduction to
$K^3$-approximate subgroups (`Group.isApproximateSubgroup_sq_of_ncard_pow_three_le`), the
nonabelian small-tripling coset-nilprogression corollary, ternary pigeonhole scale extraction
(`Group.exists_tripling_scale_of_cayleyGrowth_le`), left-coset stabilization
(`Group.finiteIndex_of_pow_subset_mul`, `Group.index_le_of_pow_subset_mul`), centralizer
extension descent (`Group.exists_finiteIndex_index_le_isNilpotentOfStep_of_quotient`), and
quantitative and qualitative recovery of Gromov's polynomial growth theorem from the
Breuillard–Green–Tao properties.

## Main declarations

* `Finset.card_mul_inv_mul_le`, `Group.ncard_mul_inv_mul_le`,
  `Group.ncard_sq_le_of_ncard_pow_three_le`, `Group.ncard_pow_le_of_ncard_pow_three_le`,
  `Group.isApproximateSubgroup_sq_of_ncard_pow_three_le`.
* `Group.exists_cosetNilprogression_tripling_of_breuillardGreenTaoCosetNilprogression`,
  `Group.exists_tripling_scale_of_cayleyGrowth_le`, `Group.finiteIndex_of_pow_subset_mul`,
  `Group.index_le_of_pow_subset_mul`, `Group.ker_conjNormal_eq_centralizer`,
  `Group.isNilpotentOfStep_centralizer_of_quotient`,
  `Group.exists_finiteIndex_index_le_isNilpotentOfStep_of_quotient`,
  `Group.exists_finiteIndex_isNilpotentOfStep_of_quotient`,
  `Group.exists_nilpotent_finiteIndex_of_breuillardGreenTaoVirtualNilpotentEnvelope`,
  `Group.isVirtuallyNilpotent_of_breuillardGreenTaoVirtualNilpotentEnvelope`,
  `Group.isVirtuallyNilpotent_of_breuillardGreenTaoCosetNilprogression`.
-/

@[expose] public section

open Set
open scoped Pointwise

/-! ### Noncommutative Ruzsa Triangle Inequality and Tao's Small-Tripling Reduction -/

section RuzsaTriangleAndSmallTripling

/-- Noncommutative Ruzsa triangle inequality for finite sets (`Finset`): for any group $G$ and
finite subsets $U, V, W \subseteq G$, $|U W^{-1}| \cdot |V| \le |U V^{-1}| \cdot |V W^{-1}|$. -/
theorem Finset.card_mul_inv_mul_le {G : Type*} [Group G] [DecidableEq G] (U V W : Finset G) :
    (U * W⁻¹).card * V.card ≤ (U * V⁻¹).card * (V * W⁻¹).card := by
  have h := Finset.ruzsa_triangle_inequality_mulInv_mulInv_mulInv U V W
  have hinv : (W * V⁻¹).card = (V * W⁻¹).card := by
    rw [← Finset.card_inv (W * V⁻¹), mul_inv_rev, inv_inv]
  rwa [hinv] at h

namespace Group
variable {G : Type*} [Group G]

/-- Noncommutative Ruzsa triangle inequality for finite subsets (`Set.ncard`): for any group $G$
and finite subsets $U, V, W \subseteq G$,
$|U W^{-1}| \cdot |V| \le |U V^{-1}| \cdot |V W^{-1}|$. -/
theorem ncard_mul_inv_mul_le {U V W : Set G} (hU : U.Finite) (hV : V.Finite) (hW : W.Finite) :
    (U * W⁻¹).ncard * V.ncard ≤ (U * V⁻¹).ncard * (V * W⁻¹).ncard := by
  classical
  have hmul_inv : ∀ {S T : Set G} (hS : S.Finite) (hT : T.Finite),
      (S * T⁻¹).ncard = (hS.toFinset * (hT.toFinset)⁻¹).card := fun hS hT ↦ by
    rw [← Set.ncard_coe_finset, Finset.coe_mul, Finset.coe_inv, hS.coe_toFinset, hT.coe_toFinset]
  have hVcard : V.ncard = hV.toFinset.card := by rw [← Set.ncard_coe_finset, hV.coe_toFinset]
  rw [hmul_inv hU hW, hmul_inv hU hV, hmul_inv hV hW, hVcard]
  exact _root_.Finset.card_mul_inv_mul_le hU.toFinset hV.toFinset hW.toFinset

/-- Square cardinality bound $|B^2| \le K |B|$ for any finite subset $B \subseteq G$ containing $1$
with $|B^3| \le K |B|$. -/
theorem ncard_sq_le_of_ncard_pow_three_le {B : Set G} {K : ℝ} (hB : B.Finite) (h1 : (1 : G) ∈ B)
    (hB3 : ((B ^ 3).ncard : ℝ) ≤ K * (B.ncard : ℝ)) :
    ((B ^ 2).ncard : ℝ) ≤ K * (B.ncard : ℝ) := by
  have hsub : B ^ 2 ⊆ B ^ 3 := Set.pow_subset_pow_right h1 (by decide)
  have hfin3 : (B ^ 3).Finite := by rw [← cayleyBall_def]; exact finite_cayleyBall hB 3
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin3)).trans hB3

private lemma card_toFinset_pow [DecidableEq G] {B : Set G} (hB : B.Finite) (k : ℕ) :
    (hB.toFinset ^ k).card = (B ^ k).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_pow, hB.coe_toFinset]

private lemma toFinset_inv_eq_self [DecidableEq G] {B : Set G} (hB : B.Finite) (hsymm : B⁻¹ = B) :
    hB.toFinset⁻¹ = hB.toFinset :=
  Finset.coe_inj.mp (by rw [Finset.coe_inv, hB.coe_toFinset, hsymm])

/-- Iterated product bound $|B^m| \le K^{m-2} |B|$ ($m \ge 3$) for any finite symmetric subset
$B \subseteq G$ satisfying $|B^3| \le K |B|$. -/
theorem ncard_pow_le_of_ncard_pow_three_le {B : Set G} {K : ℝ} {m : ℕ} (hm : 3 ≤ m)
    (hB : B.Finite) (hsymm : B⁻¹ = B) (hB3 : ((B ^ 3).ncard : ℝ) ≤ K * (B.ncard : ℝ)) :
    ((B ^ m).ncard : ℝ) ≤ K ^ (m - 2) * (B.ncard : ℝ) := by
  classical
  have hcard : hB.toFinset.card = B.ncard := by simpa using card_toFinset_pow hB 1
  have hFB3 : ((hB.toFinset ^ 3).card : ℝ) ≤ K * (hB.toFinset.card : ℝ) := by
    rwa [card_toFinset_pow, hcard]
  simpa only [card_toFinset_pow, hcard] using
    Finset.small_pow_of_small_tripling hm hFB3 (toFinset_inv_eq_self hB hsymm)

/-- **Tao's Small-Tripling Reduction**: for any group $G$, any real parameter $K$, and any finite
symmetric subset $B \subseteq G$ containing $1$ such that $|B^3| \le K |B|$, the product set
$A = B^2$ is a $K^3$-approximate subgroup of $G$. -/
theorem isApproximateSubgroup_sq_of_ncard_pow_three_le {B : Set G} {K : ℝ} (hB : B.Finite)
    (h1 : (1 : G) ∈ B) (hsymm : B⁻¹ = B) (hB3 : ((B ^ 3).ncard : ℝ) ≤ K * (B.ncard : ℝ)) :
    IsApproximateSubgroup (K ^ 3) (B ^ 2) := by
  classical
  have hcard : hB.toFinset.card = B.ncard := by simpa using card_toFinset_pow hB 1
  have hFB3 : ((hB.toFinset ^ 3).card : ℝ) ≤ K * (hB.toFinset.card : ℝ) := by
    rwa [card_toFinset_pow, hcard]
  simpa only [hB.coe_toFinset] using IsApproximateSubgroup.of_small_tripling
    (hB.mem_toFinset.mpr h1) (toFinset_inv_eq_self hB hsymm) hFB3

end Group
end RuzsaTriangleAndSmallTripling

/-! ### Small-Tripling Corollary and Recovery of Gromov's Polynomial Growth Theorem -/

namespace Group
section SmallTriplingAndGromovRecovery

/-- **Nonabelian Small-Tripling Corollary** of `Group.BreuillardGreenTaoCosetNilprogression`: for
every real $K \ge 1$, there exist uniform constants $C_{\mathrm{cov}} \ge 1$,
$C_{\mathrm{nf}} \ge 1$, and $R, S \in \mathbb{N}$ depending only on $K$ such that for every group
$G$ in universe `u` and every finite symmetric subset $B \subseteq G$ with $1 \in B$ and
$|B^3| \le K |B|$, there exist a finite translate set $X \subseteq B^8$ with
$|X| \le C_{\mathrm{cov}}$ and a coset nilprogression $P \subseteq B^8$ of rank $r \le R$ and step
$s \le S$ in $C_{\mathrm{nf}}$-normal form satisfying $B \subseteq X \cdot P$. -/
theorem exists_cosetNilprogression_tripling_of_breuillardGreenTaoCosetNilprogression.{u}
    (hBGT : BreuillardGreenTaoCosetNilprogression.{u}) {K : ℝ} (hK : 1 ≤ K) :
    ∃ (Ccov Cnf : ℝ) (R S : ℕ), 1 ≤ Ccov ∧ 1 ≤ Cnf ∧
      ∀ (G : Type u) [Group G] (B : Set G),
        B.Finite → (1 : G) ∈ B → B⁻¹ = B → ((B ^ 3).ncard : ℝ) ≤ K * (B.ncard : ℝ) →
        ∃ (X P : Set G) (r s : ℕ),
          X.Finite ∧ X ⊆ B ^ 8 ∧ r ≤ R ∧ s ≤ S ∧ IsCosetNilprogressionInNormalForm P r s Cnf ∧
          P ⊆ B ^ 8 ∧ (X.ncard : ℝ) ≤ Ccov ∧ B ⊆ X * P := by
  obtain ⟨Ccov, Cnf, R, S, hCcov, hCnf, -, hcoset⟩ :=
    breuillardGreenTaoCosetNilprogression_iff.mp hBGT (one_le_pow₀ hK (n := 3))
  refine ⟨Ccov, Cnf, R, S, hCcov, hCnf, fun G _ B hB h1 hsymm hB3 ↦ ?_⟩
  have hAfin : (B ^ 2).Finite := by rw [← cayleyBall_def]; exact finite_cayleyBall hB 2
  have hA : IsApproximateSubgroup (K ^ 3) (B ^ 2) :=
    isApproximateSubgroup_sq_of_ncard_pow_three_le hB h1 hsymm hB3
  obtain ⟨X, P, r, s, hXfin, hXA4, hrR, hsS, hP, hPA4, hXcard, hcov⟩ := hcoset G (B ^ 2) hAfin hA
  have hpow8 : (B ^ 2) ^ 4 = B ^ 8 := (pow_mul B 2 4).symm
  rw [hpow8] at hXA4 hPA4
  exact ⟨X, P, r, s, hXfin, hXA4, hrR, hsS, hP, hPA4, hXcard,
    (Set.subset_pow h1 (by decide)).trans hcov⟩

section ScaleStabilizationAndDescent
variable {G : Type*} [Group G]

/-- Ternary pigeonhole scale extraction: if a finite subset $S \subseteq G$ containing $1$
satisfies $\gamma_{G, S}(m) = |S^m| \le C m^d$ for all integers $m \ge 1$, then for every threshold
$M_0 \in \mathbb{N}$ there exists an integer $n \ge \max(M_0, 1)$ such that
$|S^{3n}| \le 3^{d+1} |S^n|$. -/
theorem exists_tripling_scale_of_cayleyGrowth_le {S : Set G} (hfin : S.Finite) (h1 : (1 : G) ∈ S)
    {C d : ℝ} (hbound : ∀ m : ℕ, 1 ≤ m → (cayleyGrowth S m : ℝ) ≤ C * (m : ℝ) ^ d) (M₀ : ℕ) :
    ∃ n : ℕ, M₀ ≤ n ∧ 1 ≤ n ∧
      ((S ^ (3 * n)).ncard : ℝ) ≤ (3 : ℝ) ^ (d + 1) * ((S ^ n).ncard : ℝ) := by
  by_contra! hcontra
  let k₀ : ℕ := M₀ + 1
  set K : ℝ := (3 : ℝ) ^ (d + 1) with hK_def
  have hind : ∀ t : ℕ, K ^ t * ((S ^ (3 ^ k₀)).ncard : ℝ) ≤ ((S ^ (3 ^ (k₀ + t))).ncard : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hm0 : M₀ ≤ 3 ^ (k₀ + t) :=
        (Nat.le_succ M₀).trans ((Nat.lt_pow_self (by decide : 1 < 3)).le.trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k₀ t)))
      have hstep := (hcontra (3 ^ (k₀ + t)) hm0 (Nat.one_le_pow _ 3 (by decide))).le
      rw [← pow_succ' 3 (k₀ + t), add_assoc k₀ t 1] at hstep
      exact (by ring : K ^ (t + 1) * ((S ^ (3 ^ k₀)).ncard : ℝ) =
        K * (K ^ t * ((S ^ (3 ^ k₀)).ncard : ℝ))).le.trans
        ((mul_le_mul_of_nonneg_left ih (by positivity)).trans hstep)
  have h1S : (1 : ℝ) ≤ ((S ^ (3 ^ k₀)).ncard : ℝ) := by
    rw [← cayleyGrowth_def]; exact_mod_cast one_le_cayleyGrowth hfin h1 (3 ^ k₀)
  obtain ⟨t, ht⟩ := exists_nat_gt (C * ((3 : ℝ) ^ k₀) ^ d)
  have hKeq : K ^ t = ((3 : ℝ) ^ d) ^ t * (3 : ℝ) ^ t := by
    rw [hK_def, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, mul_pow]
  have hlow : ((3 : ℝ) ^ d) ^ t * (3 : ℝ) ^ t ≤ ((S ^ (3 ^ (k₀ + t))).ncard : ℝ) :=
    (by rw [hKeq, mul_one] : ((3 : ℝ) ^ d) ^ t * (3 : ℝ) ^ t = K ^ t * 1).le.trans
      ((mul_le_mul_of_nonneg_left h1S (by positivity)).trans (hind t))
  have hupp : ((S ^ (3 ^ (k₀ + t))).ncard : ℝ) ≤ (C * ((3 : ℝ) ^ k₀) ^ d) * ((3 : ℝ) ^ d) ^ t := by
    have hb := hbound (3 ^ (k₀ + t)) (Nat.one_le_pow _ 3 (by decide))
    rw [cayleyGrowth_def] at hb
    refine hb.trans (le_of_eq ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ((3 : ℝ) ^ d) t, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (3 : ℝ) t, ← Real.rpow_mul (by positivity), mul_comm (t : ℝ) d, mul_assoc]
  have h3t_le : (3 : ℝ) ^ t ≤ C * ((3 : ℝ) ^ k₀) ^ d :=
    le_of_mul_le_mul_right (by linarith [hlow.trans hupp])
      (by positivity : (0 : ℝ) < ((3 : ℝ) ^ d) ^ t)
  have ht_lt : (t : ℝ) < (3 : ℝ) ^ t := by
    exact_mod_cast Nat.lt_pow_self (n := t) (by decide : 1 < 3)
  linarith

private lemma univ_quotient_subset_image_of_pow_subset_mul {S Z : Set G} (hS : IsFiniteSymmGenSet S)
    (G₀ : Subgroup G) (hZ : Z.Finite) {n : ℕ} (hZn : Z.ncard ≤ n)
    (hcov : S ^ n ⊆ Z * (G₀ : Set G)) :
    (Set.univ : Set (G ⧸ G₀)) ⊆ QuotientGroup.mk '' Z := by
  let mkQ : G → G ⧸ G₀ := QuotientGroup.mk
  let Ω : ℕ → Set (G ⧸ G₀) := fun j ↦ mkQ '' (S ^ j)
  have hΩfin : ∀ j : ℕ, (Ω j).Finite := fun j ↦
    (cayleyBall_def S j ▸ finite_cayleyBall hS.finite j).image mkQ
  have hΩsub : ∀ {i j : ℕ}, i ≤ j → Ω i ⊆ Ω j := fun hij ↦
    Set.image_mono (Set.pow_subset_pow_right hS.one_mem hij)
  have hΩ0_card : (Ω 0).ncard = 1 := by simp [Ω, pow_zero]
  have hΩn_sub : Ω n ⊆ mkQ '' Z := by
    rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_mul.mp (hcov hx) with ⟨z, hz, g₀, hg₀, rfl⟩
    exact ⟨z, hz, QuotientGroup.eq.mpr (by simpa using G₀.inv_mem hg₀)⟩
  have hΩn_le : (Ω n).ncard ≤ Z.ncard :=
    (Set.ncard_le_ncard hΩn_sub (hZ.image mkQ)).trans (Set.ncard_image_le hZ)
  have hex_eq : ∃ j < n, (Ω (j + 1)).ncard = (Ω j).ncard := by
    by_contra! hne
    have hind : ∀ k ≤ n, k + 1 ≤ (Ω k).ncard := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        have hklt : k < n := Nat.lt_of_succ_le hk
        have hlt := lt_of_le_of_ne
          (Set.ncard_le_ncard (hΩsub (Nat.le_add_right k 1)) (hΩfin (k + 1))) (hne k hklt).symm
        have hprev := ih hklt.le
        omega
    have hn1 := hind n le_rfl
    omega
  obtain ⟨j, hjlt, hj_eq⟩ := hex_eq
  have hstab : Ω (j + 1) = Ω j :=
    (Set.eq_of_subset_of_ncard_le (hΩsub (Nat.le_succ j)) hj_eq.le (hΩfin (j + 1))).symm
  have hsmul_pow : ∀ (m : ℕ) {w : G}, w ∈ S ^ m → ∀ {q : G ⧸ G₀}, q ∈ Ω j → w • q ∈ Ω j := by
    intro m
    induction m with
    | zero =>
      rintro w hw q hq
      rcases Set.mem_singleton_iff.mp (pow_zero S ▸ hw) with rfl
      simpa using hq
    | succ m ih =>
      rintro _ ⟨u, hu, s, hs, rfl⟩ _ ⟨x, hx, rfl⟩
      rw [mul_smul]
      exact ih hu (hstab ▸ ⟨s * x, pow_succ' S j ▸ ⟨s, hs, x, hx, rfl⟩, rfl⟩)
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨m, hm⟩ := hS.exists_mem_cayleyBall g
  rw [cayleyBall_def] at hm
  have hgΩj : mkQ g ∈ Ω j := by
    simpa [mkQ] using hsmul_pow m hm (hΩsub (Nat.zero_le j) ⟨1, by simp [pow_zero], rfl⟩)
  exact hΩn_sub (hΩsub hjlt.le hgΩj)

/-- Pigeonhole left-coset stabilization: if $S$ is a finite symmetric generating set containing $1$
and $S^n \subseteq Z \cdot G_0$ for a finite subset $Z \subseteq G$ with $|Z| \le n$, then $G_0$
has finite index in $G$. -/
theorem finiteIndex_of_pow_subset_mul {S Z : Set G} (hS : IsFiniteSymmGenSet S) (G₀ : Subgroup G)
    (hZ : Z.Finite) {n : ℕ} (hZn : Z.ncard ≤ n) (hcov : S ^ n ⊆ Z * (G₀ : Set G)) :
    G₀.FiniteIndex := by
  have huniv := univ_quotient_subset_image_of_pow_subset_mul hS G₀ hZ hZn hcov
  have : Finite (G ⧸ G₀) := Set.finite_univ_iff.mp ((hZ.image QuotientGroup.mk).subset huniv)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Quantitative left-coset stabilization bound: if $S$ is a finite symmetric generating set
containing $1$ and $S^n \subseteq Z \cdot G_0$ for a finite subset $Z \subseteq G$ with
$|Z| \le n$, then $[G : G_0] \le |Z|$. -/
theorem index_le_of_pow_subset_mul {S Z : Set G} (hS : IsFiniteSymmGenSet S) (G₀ : Subgroup G)
    (hZ : Z.Finite) {n : ℕ} (hZn : Z.ncard ≤ n) (hcov : S ^ n ⊆ Z * (G₀ : Set G)) :
    G₀.index ≤ Z.ncard := by
  have huniv := univ_quotient_subset_image_of_pow_subset_mul hS G₀ hZ hZn hcov
  rw [Subgroup.index, ← Set.ncard_univ]
  exact (Set.ncard_le_ncard huniv (hZ.image QuotientGroup.mk)).trans (Set.ncard_image_le hZ)

/-- The kernel of the conjugation action `MulAut.conjNormal` of $G_0$ on a normal subgroup
$H \trianglelefteq G_0$ is the centralizer $C_{G_0}(H)$. -/
theorem ker_conjNormal_eq_centralizer {G₀ : Type*} [Group G₀] (H : Subgroup G₀) [H.Normal] :
    (MulAut.conjNormal (H := H)).ker = Subgroup.centralizer (H : Set G₀) := by
  ext g
  simp only [MonoidHom.mem_ker, MulEquiv.ext_iff, Subtype.ext_iff, MulAut.conjNormal_apply,
    MulAut.one_apply, Subgroup.mem_centralizer_iff, Subtype.forall, SetLike.mem_coe]
  exact forall₂_congr fun _ _ ↦ by rw [mul_inv_eq_iff_eq_mul, eq_comm]

/-- Central extension step increment: if $H \trianglelefteq G_0$ and $G_0 / H$ is nilpotent of step
at most $s$, then the centralizer $C_{G_0}(H)$ is nilpotent of step at most $s + 1$. -/
theorem isNilpotentOfStep_centralizer_of_quotient {G₀ : Type*} [Group G₀] (H : Subgroup G₀)
    [H.Normal] {s : ℕ} (hnil : IsNilpotentOfStep (G₀ ⧸ H) s) :
    IsNilpotentOfStep (Subgroup.centralizer (H : Set G₀)) (s + 1) := by
  let C : Subgroup G₀ := Subgroup.centralizer (H : Set G₀)
  let φ : C →* G₀ ⧸ H := (QuotientGroup.mk' H).comp C.subtype
  have hmap_bot : (lowerCentralSeriesOne C (s + 1)).map φ = ⊥ :=
    eq_bot_iff.mpr ((map_lowerCentralSeriesOne_le φ (s + 1)).trans
      (isNilpotentOfStep_iff.mp hnil).le)
  have hcenter : lowerCentralSeriesOne C (s + 1) ≤ Subgroup.center C := by
    intro x hx
    have hφx : φ x = 1 := Subgroup.mem_bot.mp (hmap_bot ▸ Subgroup.mem_map_of_mem φ hx)
    have hxH : (x : G₀) ∈ H := (QuotientGroup.eq_one_iff (x : G₀)).mp hφx
    rw [Subgroup.mem_center_iff]
    intro c; ext; simp only [Subgroup.coe_mul]
    exact (Subgroup.mem_centralizer_iff.mp c.property (x : G₀) hxH).symm
  rw [isNilpotentOfStep_iff, lowerCentralSeriesOne_succ_eq_commutator C (Nat.le_add_left 1 s),
    eq_bot_iff, Subgroup.commutator_le]
  intro x hx y _
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_center_iff.mp (hcenter hx) y).symm

/-- Quantitative centralizer extension descent: if $G_0 \le G$ has finite index and
$H \trianglelefteq G_0$ is a finite normal subgroup such that $G_0 / H$ is nilpotent of step at
most $s$, then the image of $C_{G_0}(H)$ in $G$ has finite index at most
$[G : G_0] \cdot |H|!$ in $G$ and is nilpotent of step at most $s + 1$. -/
theorem exists_finiteIndex_index_le_isNilpotentOfStep_of_quotient (G₀ : Subgroup G)
    [G₀.FiniteIndex] (H : Subgroup G₀) [H.Normal] (hHfin : (H : Set G₀).Finite) {s : ℕ}
    (hnil : IsNilpotentOfStep (G₀ ⧸ H) s) :
    ∃ Γ : Subgroup G,
      Γ.FiniteIndex ∧ Γ.index ≤ G₀.index * (Nat.card H).factorial ∧
      IsNilpotentOfStep Γ (s + 1) := by
  have : Finite H := hHfin.to_subtype
  let ψ : G₀ →* MulAut H := MulAut.conjNormal (H := H)
  let C : Subgroup G₀ := Subgroup.centralizer (H : Set G₀)
  have hker : ψ.ker = C := ker_conjNormal_eq_centralizer H
  have : C.FiniteIndex := hker ▸ inferInstance
  have hC_idx : C.index ≤ (Nat.card H).factorial := by
    let f : G₀ ⧸ C → Equiv.Perm H := fun q ↦
      (QuotientGroup.kerLift ψ (QuotientGroup.quotientMulEquivOfEq hker.symm q)).toEquiv
    have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦
      (QuotientGroup.quotientMulEquivOfEq hker.symm).injective
        (QuotientGroup.kerLift_injective ψ (MulEquiv.ext fun x ↦ Equiv.congr_fun hq x))
    have hcard : Nat.card (G₀ ⧸ C) ≤ Nat.card (Equiv.Perm H) :=
      Nat.card_le_card_of_injective f hf_inj
    rwa [← Subgroup.index, Nat.card_perm] at hcard
  let Γ : Subgroup G := C.map G₀.subtype
  have hle : Γ ≤ G₀ := Subgroup.map_subtype_le C
  have hrel : Γ.relIndex G₀ = C.index := by
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
      C.comap_map_eq_self_of_injective G₀.subtype_injective]
  have hΓ_idx_eq : Γ.index = C.index * G₀.index := by
    rw [← Subgroup.relIndex_mul_index hle, hrel]
  have hΓ_fi : Γ.FiniteIndex := ⟨by
    rw [hΓ_idx_eq]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  let e : C ≃* Γ := C.equivMapOfInjective G₀.subtype G₀.subtype_injective
  refine ⟨Γ, hΓ_fi, ?_, (isNilpotentOfStep_congr e).mp
    (isNilpotentOfStep_centralizer_of_quotient H hnil)⟩
  rw [hΓ_idx_eq, mul_comm]
  exact Nat.mul_le_mul_left G₀.index hC_idx

/-- Centralizer extension descent: if $G_0 \le G$ has finite index and $H \trianglelefteq G_0$ is a
finite normal subgroup such that $G_0 / H$ is nilpotent of step at most $s$, then the image of
$C_{G_0}(H)$ in $G$ has finite index in $G$ and is nilpotent of step at most $s + 1$. -/
theorem exists_finiteIndex_isNilpotentOfStep_of_quotient (G₀ : Subgroup G) [G₀.FiniteIndex]
    (H : Subgroup G₀) [H.Normal] (hHfin : (H : Set G₀).Finite) {s : ℕ}
    (hnil : IsNilpotentOfStep (G₀ ⧸ H) s) :
    ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ IsNilpotentOfStep Γ (s + 1) :=
  let ⟨Γ, hfin, _, hstep⟩ :=
    exists_finiteIndex_index_le_isNilpotentOfStep_of_quotient G₀ H hHfin hnil
  ⟨Γ, hfin, hstep⟩

private lemma exists_finiteIndex_isNilpotentOfStep_of_cayleyGrowth_le {S : Set G}
    (hS : IsFiniteSymmGenSet S) {C d M : ℝ} {s r : ℕ}
    (hbound : ∀ m : ℕ, 1 ≤ m → (cayleyGrowth S m : ℝ) ≤ C * (m : ℝ) ^ d)
    (henv : ∀ A : Set G, A.Finite → IsApproximateSubgroup (((3 : ℝ) ^ (d + 1)) ^ 3) A →
      ∃ (G₀ : Subgroup G) (H : Subgroup G₀) (_ : H.Normal),
        IsVirtuallyNilpotentEnvelope A G₀ H r s M) :
    ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ IsNilpotentOfStep Γ (s + 1) := by
  let K : ℝ := (3 : ℝ) ^ (d + 1)
  obtain ⟨M₀, hMM₀⟩ := exists_nat_ge M
  obtain ⟨n, hM₀n, _, htri⟩ :=
    exists_tripling_scale_of_cayleyGrowth_le hS.finite hS.one_mem hbound M₀
  have hBfin : (S ^ n).Finite := cayleyBall_def S n ▸ finite_cayleyBall hS.finite n
  have hB1 : (1 : G) ∈ S ^ n := Set.one_mem_pow hS.one_mem
  have hBsymm : (S ^ n)⁻¹ = S ^ n := by rw [← inv_pow, hS.inv_eq_self]
  have hB3 : (((S ^ n) ^ 3).ncard : ℝ) ≤ K * ((S ^ n).ncard : ℝ) := by
    rwa [← pow_mul, mul_comm n 3]
  have hAfin : ((S ^ n) ^ 2).Finite := cayleyBall_def (S ^ n) 2 ▸ finite_cayleyBall hBfin 2
  have hA : IsApproximateSubgroup (K ^ 3) ((S ^ n) ^ 2) :=
    isApproximateSubgroup_sq_of_ncard_pow_three_le hBfin hB1 hBsymm hB3
  obtain ⟨G₀, H, hHnorm, henv₀⟩ := henv ((S ^ n) ^ 2) hAfin hA
  obtain ⟨-, hHfin, -, -, hnil, ⟨Z, hZfin, -, hZM, hZcov⟩⟩ :=
    (isVirtuallyNilpotentEnvelope_iff _ _ _ _ _ _).mp henv₀
  have hZn : Z.ncard ≤ n := (Nat.cast_le.mp (hZM.trans hMM₀)).trans hM₀n
  have hSn_cov : S ^ n ⊆ Z * (G₀ : Set G) := (Set.subset_pow hB1 (by decide)).trans hZcov
  have : G₀.FiniteIndex := finiteIndex_of_pow_subset_mul hS G₀ hZfin hZn hSn_cov
  exact exists_finiteIndex_isNilpotentOfStep_of_quotient G₀ H hHfin hnil

end ScaleStabilizationAndDescent

/-- **Quantitative Recovery of Gromov's Polynomial Growth Theorem** from
`Group.BreuillardGreenTaoVirtualNilpotentEnvelope`: if $G$ is generated by a finite symmetric set
$S$ containing $1$ with $\gamma_{G, S}(m) = |S^m| \le C m^d$ for all $m \ge 1$ ($d \ge 0$), then $G$
contains a finite-index subgroup $\Gamma \le G$ that is nilpotent of step at most $s + 1$ with
$s \le 6 \lfloor \log_2 ((3^{d+1})^3) \rfloor + 6$. -/
theorem exists_nilpotent_finiteIndex_of_breuillardGreenTaoVirtualNilpotentEnvelope.{u}
    (hBGT : BreuillardGreenTaoVirtualNilpotentEnvelope.{u}) {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {C d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ m : ℕ, 1 ≤ m → (cayleyGrowth S m : ℝ) ≤ C * (m : ℝ) ^ d) :
    ∃ (Γ : Subgroup G) (s : ℕ),
      Γ.FiniteIndex ∧ IsNilpotentOfStep Γ (s + 1) ∧
      (s : ℤ) ≤ 6 * ⌊Real.logb 2 (((3 : ℝ) ^ (d + 1)) ^ 3)⌋ + 6 := by
  have hK1 : 1 ≤ (3 : ℝ) ^ (d + 1) := Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨M, s, r, _, hslog, henv⟩ :=
    breuillardGreenTaoVirtualNilpotentEnvelope_iff.mp hBGT (one_le_pow₀ hK1 (n := 3))
  obtain ⟨Γ, hΓfi, hΓnil⟩ :=
    exists_finiteIndex_isNilpotentOfStep_of_cayleyGrowth_le hS hbound (henv G)
  exact ⟨Γ, s, hΓfi, hΓnil, hslog⟩

/-- **Recovery of Gromov's Polynomial Growth Theorem** from
`Group.BreuillardGreenTaoVirtualNilpotentEnvelope`: every group $G$ generated by a finite symmetric
subset $S$ containing $1$ of polynomial growth (`Group.HasPolynomialGrowthSet S`) is virtually
nilpotent (`Group.IsVirtuallyNilpotent G`). -/
theorem isVirtuallyNilpotent_of_breuillardGreenTaoVirtualNilpotentEnvelope.{u}
    (hBGT : BreuillardGreenTaoVirtualNilpotentEnvelope.{u}) {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hpoly : HasPolynomialGrowthSet S) :
    IsVirtuallyNilpotent G := by
  obtain ⟨C, _, d, hd, hbound⟩ := hasPolynomialGrowthSet_iff.mp hpoly
  obtain ⟨Γ, s, hΓfi, hΓnil, -⟩ :=
    exists_nilpotent_finiteIndex_of_breuillardGreenTaoVirtualNilpotentEnvelope hBGT hS hd hbound
  exact (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mpr ⟨Γ, s + 1, hΓfi, hΓnil⟩

/-- **Recovery of Gromov's Polynomial Growth Theorem** from
`Group.BreuillardGreenTaoCosetNilprogression`: every group $G$ generated by a finite symmetric
subset $S$ containing $1$ of polynomial growth (`Group.HasPolynomialGrowthSet S`) is virtually
nilpotent (`Group.IsVirtuallyNilpotent G`). -/
theorem isVirtuallyNilpotent_of_breuillardGreenTaoCosetNilprogression.{u}
    (hBGT : BreuillardGreenTaoCosetNilprogression.{u}) {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hpoly : HasPolynomialGrowthSet S) :
    IsVirtuallyNilpotent G := by
  obtain ⟨C, _, d, hd, hbound⟩ := hasPolynomialGrowthSet_iff.mp hpoly
  have hK1 : 1 ≤ (3 : ℝ) ^ (d + 1) := Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨M, s, r, _, _, henv⟩ :=
    exists_isVirtuallyNilpotentEnvelope_of_breuillardGreenTaoCosetNilprogression hBGT
      (one_le_pow₀ hK1 (n := 3))
  obtain ⟨Γ, hΓfi, hΓnil⟩ :=
    exists_finiteIndex_isNilpotentOfStep_of_cayleyGrowth_le hS hbound (henv G)
  exact (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mpr ⟨Γ, s + 1, hΓfi, hΓnil⟩

end SmallTriplingAndGromovRecovery
end Group

end
