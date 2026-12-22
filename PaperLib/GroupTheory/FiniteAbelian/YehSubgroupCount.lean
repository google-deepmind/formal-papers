module

public import PaperLib.GroupTheory.FiniteAbelian.MaximalCyclicQuotient
public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import Mathlib.Basic.Real.Basic

import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.GroupTheory.Torsion.Decomposition

/-!
# Yeh's Prime-Power Subgroup-Counting Theorem and Homocyclic Ratio Bounds

Subgroup-counting theory for finite additive abelian groups:
1. Orbit–stabilizer identity (`isoSubgroupCount_mul_card_aut_eq_card_injective_hom`), intrinsic
   threshold rank (`yehRankCount`), and ascending-type cutoff (`yehThreshold`).
2. Injective homomorphism and automorphism counts for prime-power abelian groups
   (`card_injective_hom_pi_zmod_prime_pow`, `card_addEquiv_pi_zmod_prime_pow`).
3. Yeh's 1948 prime-power subgroup-counting theorem: division-free in $\mathbb{N}$
   (`isoSubgroupCount_pi_zmod_prime_pow_mul_aut`) and exact $\mathbb{R}$ formulas
   (`yeh_isoSubgroupCount_eq_real`, `yeh_isoSubgroupCount_monotone_eq_real`).
4. Homocyclic specialization, quotient ratio bounds (`zmodPowSubgroupCount_lower_bound`,
   `zmodPowSubgroupCount_le_card_pow`, `zmodPowSubgroupCount_quotient_ratio_bound`), and
   `[Nontrivial]` witnesses.

## Main declarations

- `AddCommGroup.isoSubgroupCount_mul_card_aut_eq_card_injective_hom`,
  `AddCommGroup.yehRankCount`, `AddCommGroup.yehRankCount_eq_pRank_nsmulSubgroup`,
  `AddCommGroup.yehThreshold`, `AddCommGroup.card_ulmSubgroup_eq_pow_yehRankCount`,
  `AddCommGroup.card_nsmulKerSubgroup_pow_eq_mul_pow_yehRankCount`,
  `AddCommGroup.yehRankCount_pi_zmod_prime_pow`.
- `AddCommGroup.card_injective_hom_pi_zmod_prime_pow`,
  `AddCommGroup.card_addEquiv_pi_zmod_prime_pow`.
- `AddCommGroup.yehBlockExponents`, `AddCommGroup.yehExponent`,
  `AddCommGroup.isoSubgroupCount_pi_zmod_prime_pow_mul_aut`,
  `AddCommGroup.yeh_isoSubgroupCount_eq_real`,
  `AddCommGroup.yeh_isoSubgroupCount_monotone_eq_real`.
- `AddCommGroup.zmodPowSubgroupLowerConst`,
  `AddCommGroup.zmodPowSubgroupCount_prime_pow_mul_denom`,
  `AddCommGroup.zmodPowSubgroupCount_prime_pow_lower_bound`,
  `AddCommGroup.zmodPowSubgroupCount_lower_bound_nat`,
  `AddCommGroup.zmodPowSubgroupCount_lower_bound`,
  `AddCommGroup.zmodPowSubgroupCount_le_card_pow`,
  `AddCommGroup.zmodPowSubgroupCount_quotient_le_card_pow`,
  `AddCommGroup.zmodPowSubgroupCount_quotient_ratio_bound_nat`,
  `AddCommGroup.zmodPowSubgroupCount_quotient_ratio_bound`.
- `AddCommGroup.isoSubgroupCount_zmod_four_prod_zmod_two_zmod_two`,
  `AddCommGroup.isoSubgroupCount_zmod_four_prod_zmod_two_zmod_four`,
  `AddCommGroup.zmodPowSubgroupCount_fin_three_zmod_two`.
-/

public section

namespace AddCommGroup

/-! ### 1. Orbit–stabilizer identity, intrinsic rank counts, and thresholds -/

section OrbitStabilizerAndRank

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun a ↦ ¬ p a).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h),
    Finset.filter_union_filter_not_eq]

private lemma chooseEquiv_comp_rangeRestrict {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (K L : AddSubgroup G) (hK : Nonempty (K ≃+ H)) (hL : Nonempty (L ≃+ H))
    (σ : H ≃+ H) (f : H →+ G) (hL_eq : L = K) (hfr : f.range = L)
    (hval : ∀ x, f x = (hK.some.symm (σ x) : G)) (x : H) :
    hL.some ⟨f x, hfr ▸ AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ = σ x := by
  subst hL_eq
  rw [show (⟨f x, hfr ▸ AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ : L) = hK.some.symm (σ x) from
    Subtype.ext (hval x), AddEquiv.apply_symm_apply]

/-- **Orbit–stabilizer identity for subgroup counting**: for any additive commutative groups $G$
and $H$, `isoSubgroupCount G H * |Aut(H)| = #{injective H →+ G}`. -/
theorem isoSubgroupCount_mul_card_aut_eq_card_injective_hom (G H : Type*)
    [AddCommGroup G] [AddCommGroup H] :
    isoSubgroupCount G H * Nat.card (H ≃+ H) =
      Nat.card {f : H →+ G // Function.Injective f} := by
  rw [isoSubgroupCount_def, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨⟨K, hK⟩, σ⟩ ↦
        ⟨K.subtype.comp (σ.trans hK.some.symm).toAddMonoidHom,
          K.subtype_injective.comp (σ.trans hK.some.symm).injective⟩
      invFun := fun ⟨f, hf⟩ ↦
        let ψ : H ≃+ f.range := AddEquiv.ofBijective f.rangeRestrict
          ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
        ⟨⟨f.range, ⟨ψ.symm⟩⟩, ψ.trans (Nonempty.some ⟨ψ.symm⟩)⟩
      left_inv := fun ⟨⟨K, hK⟩, σ⟩ ↦ by
        set f : H →+ G := K.subtype.comp (σ.trans hK.some.symm).toAddMonoidHom
        have hfr : f.range = K := by
          ext y
          refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (hK.some.symm (σ x)).property,
            fun hy ↦ ⟨σ.symm (hK.some ⟨y, hy⟩), ?_⟩⟩
          change (hK.some.symm (σ (σ.symm (hK.some ⟨y, hy⟩))) : G) = y
          rw [σ.apply_symm_apply, hK.some.symm_apply_apply]
        exact Prod.ext (Subtype.ext hfr) (AddEquiv.ext fun x ↦
          chooseEquiv_comp_rangeRestrict K f.range hK _ σ f hfr rfl (fun _ ↦ rfl) x)
      right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| AddMonoidHom.ext fun x ↦ by
        let ψ : H ≃+ f.range := AddEquiv.ofBijective f.rangeRestrict
          ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
        change ((Nonempty.some ⟨ψ.symm⟩).symm ((Nonempty.some ⟨ψ.symm⟩) (ψ x)) : G) = f x
        rw [AddEquiv.symm_apply_apply]; rfl }

/-- The intrinsic *$p$-power threshold rank* of an additive commutative group $G$ at exponent $e$:
for $e \ge 1$ it equals $v_p(|S_p(e - 1, G)|)$ (counting cyclic $p$-power summands of $G$ of order
at least $p^e$), and $0$ for $e = 0$. -/
noncomputable def yehRankCount (G : Type*) [AddCommGroup G] (p e : ℕ) : ℕ :=
  if e = 0 then 0 else (Nat.card (ulmSubgroup G p (e - 1))).factorization p

theorem yehRankCount_def (G : Type*) [AddCommGroup G] (p e : ℕ) :
    yehRankCount G p e =
      if e = 0 then 0 else (Nat.card (ulmSubgroup G p (e - 1))).factorization p := (rfl)

@[simp] theorem yehRankCount_zero_right (G : Type*) [AddCommGroup G] (p : ℕ) :
    yehRankCount G p 0 = 0 := by simp [yehRankCount_def]

theorem yehRankCount_succ (G : Type*) [AddCommGroup G] (p k : ℕ) :
    yehRankCount G p (k + 1) = (Nat.card (ulmSubgroup G p k)).factorization p := by
  simp [yehRankCount_def]

@[simp] theorem yehRankCount_one (G : Type*) [AddCommGroup G] (p : ℕ) :
    yehRankCount G p 1 = pRank G p := by
  rw [yehRankCount_succ G p 0, ulmSubgroup_zero_right, pRank_def]

/-- For $e \ge 1$, `yehRankCount G p e` equals `pRank (nsmulSubgroup G (p ^ (e - 1))) p`. -/
theorem yehRankCount_eq_pRank_nsmulSubgroup (G : Type*) [AddCommGroup G] {p e : ℕ}
    (he : 1 ≤ e) : yehRankCount G p e = pRank (nsmulSubgroup G (p ^ (e - 1))) p := by
  have heq : AddSubgroup.torsionBy (nsmulSubgroup G (p ^ (e - 1))) (p : ℤ) ≃+
      ulmSubgroup G p (e - 1) :=
    { toFun := fun x ↦ ⟨x.val.val, mem_ulmSubgroup_iff.mpr ⟨mem_nsmulSubgroup_iff.mp x.val.property,
          congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp x.property)⟩⟩
      invFun := fun y ↦ ⟨⟨y.val, mem_nsmulSubgroup_iff.mpr (mem_ulmSubgroup_iff.mp y.property).1⟩,
        AddSubgroup.torsionBy.nsmul_iff.mpr (Subtype.ext (mem_ulmSubgroup_iff.mp y.property).2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  rw [yehRankCount_def, pRank_def, Nat.card_congr heq.toEquiv]; split_ifs
  · omega
  · rfl

/-- Additive equivalences preserve `yehRankCount`. -/
theorem yehRankCount_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (p k : ℕ) : yehRankCount G p k = yehRankCount H p k := by
  rw [yehRankCount_def, yehRankCount_def]; split_ifs
  · rfl
  · rw [Nat.card_congr (e.ulmSubgroupCongr p (k - 1)).toEquiv]

/-- For finite $G$, prime $p$, and $e \ge 1$, $|S_p(e - 1, G)| = p^{\mathrm{yehRankCount}(G,p,e)}$.
-/
theorem card_ulmSubgroup_eq_pow_yehRankCount (G : Type*) [AddCommGroup G] [Finite G]
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Nat.card (ulmSubgroup G p (e - 1)) = p ^ yehRankCount G p e := by
  have htop : AddSubgroup.torsionBy (ulmSubgroup G p (e - 1)) (p : ℤ) = ⊤ := by
    ext x; simp [Subtype.ext_iff, (mem_ulmSubgroup_iff.mp x.property).2]
  have hcard := card_torsionBy_prime_eq_pow_pRank (G := ulmSubgroup G p (e - 1)) hp
  rw [pRank_def, htop, AddSubgroup.card_top] at hcard
  rw [yehRankCount_def]; split_ifs
  · omega
  · exact hcard

/-- Monotonicity of `yehRankCount` on positive exponents: $1 \le e_1 \le e_2$ implies
`yehRankCount G p e₂ ≤ yehRankCount G p e₁`. -/
theorem yehRankCount_le_of_le (G : Type*) [AddCommGroup G] [Finite G] {p e₁ e₂ : ℕ}
    (hp : p.Prime) (he₁ : 1 ≤ e₁) (hle : e₁ ≤ e₂) :
    yehRankCount G p e₂ ≤ yehRankCount G p e₁ := by
  have hcard : Nat.card (ulmSubgroup G p (e₂ - 1)) ≤ Nat.card (ulmSubgroup G p (e₁ - 1)) :=
    Nat.card_mono (Set.toFinite _) (ulmSubgroup_antitone G p (Nat.sub_le_sub_right hle 1))
  rw [card_ulmSubgroup_eq_pow_yehRankCount G hp (le_trans he₁ hle),
    card_ulmSubgroup_eq_pow_yehRankCount G hp he₁] at hcard
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard

private def powPredMulHom (G : Type*) [AddCommGroup G] (p e : ℕ) (he : 1 ≤ e) :
    nsmulKerSubgroup G (p ^ e) →+ ulmSubgroup G p (e - 1) where
  toFun x := ⟨p ^ (e - 1) • x.val, mem_ulmSubgroup_iff.mpr ⟨⟨x.val, rfl⟩, by
    rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel he]
    exact mem_nsmulKerSubgroup_iff.mp x.property⟩⟩
  map_zero' := Subtype.ext (nsmul_zero _)
  map_add' _ _ := Subtype.ext (nsmul_add _ _ _)

private lemma powPredMulHom_surjective (G : Type*) [AddCommGroup G] (p e : ℕ) (he : 1 ≤ e) :
    Function.Surjective (powPredMulHom G p e he) := fun ⟨_, hy⟩ ↦
  let ⟨⟨x, hx⟩, hpy⟩ := mem_ulmSubgroup_iff.mp hy
  ⟨⟨x, mem_nsmulKerSubgroup_iff.mpr <| by
    rw [← Nat.sub_add_cancel he, pow_succ', mul_nsmul', hx, hpy]⟩, Subtype.ext hx⟩

private def powPredMulHomKerEquiv (G : Type*) [AddCommGroup G] (p e : ℕ) (he : 1 ≤ e) :
    (powPredMulHom G p e he).ker ≃+ nsmulKerSubgroup G (p ^ (e - 1)) where
  toFun x := ⟨x.val.val, mem_nsmulKerSubgroup_iff.mpr (congrArg Subtype.val x.property)⟩
  invFun y := ⟨⟨y.val, mem_nsmulKerSubgroup_iff.mpr <| by
    rw [show p ^ e = p * p ^ (e - 1) by rw [← pow_succ', Nat.sub_add_cancel he],
      mul_nsmul', mem_nsmulKerSubgroup_iff.mp y.property, nsmul_zero]⟩,
    Subtype.ext (mem_nsmulKerSubgroup_iff.mp y.property)⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- Exact torsion-step cardinality identity: for finite $G$, prime $p$, and $e \ge 1$,
$|G[p^e]| = |G[p^{e - 1}]| \cdot p^{\mathrm{yehRankCount}(G, p, e)}$. -/
theorem card_nsmulKerSubgroup_pow_eq_mul_pow_yehRankCount (G : Type*) [AddCommGroup G] [Finite G]
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Nat.card (nsmulKerSubgroup G (p ^ e)) =
      Nat.card (nsmulKerSubgroup G (p ^ (e - 1))) * p ^ yehRankCount G p e := by
  let φ := powPredMulHom G p e he
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
    Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective φ (powPredMulHom_surjective G p e he)).toEquiv,
    Nat.card_congr (powPredMulHomKerEquiv G p e he).toEquiv,
    card_ulmSubgroup_eq_pow_yehRankCount G hp he, mul_comm]

/-- For prime $p$ and $e \ge 1$, `yehRankCount (∀ i : ι, ZMod (p ^ α i)) p e` counts the indices
$i \in \iota$ satisfying $e \le \alpha_i$. -/
theorem yehRankCount_pi_zmod_prime_pow {ι : Type*} [Fintype ι] {p e : ℕ} (hp : p.Prime)
    (α : ι → ℕ) (he : 1 ≤ e) :
    yehRankCount (∀ i : ι, ZMod (p ^ α i)) p e =
      (Finset.univ.filter fun i : ι ↦ e ≤ α i).card := by
  have : ∀ i, NeZero (p ^ α i) := fun i ↦ ⟨pow_ne_zero (α i) hp.ne_zero⟩
  apply Nat.pow_right_injective hp.two_le; dsimp only
  rw [← card_ulmSubgroup_eq_pow_yehRankCount _ hp he,
    Nat.card_congr (ulmSubgroupPiEquiv (fun i : ι ↦ ZMod (p ^ α i)) p (e - 1)).toEquiv,
    Nat.card_pi]
  have hterm (i : ι) :
      Nat.card (ulmSubgroup (ZMod (p ^ α i)) p (e - 1)) = if e ≤ α i then p else 1 := by
    rw [card_ulmSubgroup_zmod hp (e - 1), hp.factorization_pow, Finsupp.single_eq_same]
    exact if_congr (by omega) rfl rfl
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- The *Yeh threshold cutoff* $\nu(k, x) = |\{j \in \mathrm{Fin}\,\eta \mid k_j < x\}|$. -/
def yehThreshold {η : ℕ} (k : Fin η → ℕ) (x : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin η ↦ k j < x).card

theorem yehThreshold_def {η : ℕ} (k : Fin η → ℕ) (x : ℕ) :
    yehThreshold k x = (Finset.univ.filter fun j : Fin η ↦ k j < x).card := (rfl)

theorem yehThreshold_le {η : ℕ} (k : Fin η → ℕ) (x : ℕ) : yehThreshold k x ≤ η := by
  rw [yehThreshold_def]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- Complementary partition identity: for $e \ge 1$,
`yehRankCount (∀ j : Fin η, ZMod (p ^ k j)) p e + yehThreshold k e = η`. -/
theorem yehRankCount_pi_zmod_prime_pow_add_yehThreshold {η p e : ℕ} (hp : p.Prime)
    (k : Fin η → ℕ) (he : 1 ≤ e) :
    yehRankCount (∀ j : Fin η, ZMod (p ^ k j)) p e + yehThreshold k e = η := by
  rw [yehRankCount_pi_zmod_prime_pow hp k he, yehThreshold_def,
    show Finset.univ.filter (fun j : Fin η ↦ k j < e) =
      Finset.univ.filter (fun j : Fin η ↦ ¬ e ≤ k j) by ext j; simp [not_le],
    card_filter_add_not, Finset.card_univ, Fintype.card_fin]

/-- For `Monotone k`, $j < \mathrm{yehThreshold}\,k\,x \iff k_j < x$. -/
theorem lt_yehThreshold_iff_of_monotone {η : ℕ} {k : Fin η → ℕ} (hk : Monotone k) (x : ℕ)
    (j : Fin η) : j.val < yehThreshold k x ↔ k j < x := by
  set S := Finset.univ.filter fun i : Fin η ↦ k i < x; change j.val < S.card ↔ k j < x
  refine ⟨fun hlt ↦ ?_, fun hkj ↦ ?_⟩
  · by_contra hge; push Not at hge
    have hsub : S ⊆ Finset.Iio j := fun i hi ↦ Finset.mem_Iio.mpr <| by
      by_contra hij; push Not at hij
      exact absurd (lt_of_le_of_lt (le_trans hge (hk hij)) (Finset.mem_filter.mp hi).2)
        (lt_irrefl _)
    exact absurd (lt_of_lt_of_le hlt ((Finset.card_le_card hsub).trans_eq (Fin.card_Iio j)))
      (lt_irrefl _)
  · have hsub : Finset.Iic j ⊆ S := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hk (Finset.mem_Iic.mp hi)) hkj⟩
    have := (Fin.card_Iic j) ▸ Finset.card_le_card hsub; omega

theorem yehThreshold_le_iff_of_monotone {η : ℕ} {k : Fin η → ℕ} (hk : Monotone k) (x : ℕ)
    (j : Fin η) : yehThreshold k x ≤ j.val ↔ x ≤ k j := by
  rw [← not_lt, lt_yehThreshold_iff_of_monotone hk, not_lt]

end OrbitStabilizerAndRank

/-! ### 2. Counting injective homomorphisms and automorphisms of prime-power abelian groups -/

section InjectiveHomCount

private lemma mod_nsmul_eq {G : Type*} [AddCommGroup G] {d : ℕ} {x : G} (hx : d • x = 0)
    (a : ℕ) : (a % d) • x = a • x := by
  conv_rhs => rw [← Nat.mod_add_div' a d, add_nsmul, mul_nsmul', hx, nsmul_zero, add_zero]

private def piZModHomEquiv {G : Type*} [AddCommGroup G] {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ i, 0 < d i) :
    ((∀ i : Fin m, ZMod (d i)) →+ G) ≃ ∀ i : Fin m, nsmulKerSubgroup G (d i) where
  toFun f i := ⟨f (Pi.single i 1), mem_nsmulKerSubgroup_iff.mpr <| by
    have : NeZero (d i) := ⟨(hd i).ne'⟩
    have h0 : d i • Pi.single (M := fun j : Fin m ↦ ZMod (d j)) i (1 : ZMod (d i)) = 0 := by
      ext j; by_cases hji : j = i
      · subst hji; simp [nsmul_eq_mul]
      · simp [Pi.single_eq_of_ne hji]
    rw [← map_nsmul, h0, map_zero]⟩
  invFun g :=
    { toFun := fun x ↦ ∑ i : Fin m, (x i).val • (g i).val
      map_zero' := by simp
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have : NeZero (d i) := ⟨(hd i).ne'⟩
        rw [Pi.add_apply, ZMod.val_add, mod_nsmul_eq (mem_nsmulKerSubgroup_iff.mp (g i).property),
          add_nsmul] }
  left_inv f := AddMonoidHom.ext fun x ↦ by
    change ∑ i : Fin m, (x i).val • f (Pi.single i 1) = f x
    have hdecomp :
        x = ∑ i : Fin m, (x i).val • Pi.single (M := fun j : Fin m ↦ ZMod (d j)) i 1 := by
      ext j; have : NeZero (d j) := ⟨(hd j).ne'⟩
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij.symm, nsmul_zero])
        (by simp), Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_rhs => rw [hdecomp]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_nsmul f _ _).symm
  right_inv g := funext fun i ↦ Subtype.ext <| by
    have : NeZero (d i) := ⟨(hd i).ne'⟩
    change ∑ j : Fin m, (Pi.single (M := fun k : Fin m ↦ ZMod (d k)) i 1 j).val • (g j).val =
      (g i).val
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, ZMod.val_zero, zero_nsmul]) (by simp),
      Pi.single_eq_same, show (1 : ZMod (d i)).val = 1 % d i from by
        simpa using ZMod.val_natCast (n := d i) 1,
      mod_nsmul_eq (mem_nsmulKerSubgroup_iff.mp (g i).property), one_nsmul]

private lemma injective_of_socle_injective {H G : Type*} [AddCommGroup H] [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) (hH : IsAddPGroup p H) {f : H →+ G}
    (hsoc : ∀ x : H, p • x = 0 → f x = 0 → x = 0) : Function.Injective f := by
  have : Fact p.Prime := ⟨hp⟩
  rw [injective_iff_map_eq_zero]; intro x hfx; by_contra hx0
  obtain ⟨k, hk⟩ := (IsAddPGroup.iff_addOrderOf.mp hH) x
  have hk_pos : 0 < k := by
    by_contra hk0
    have h1 : 1 • x = 0 := (by rw [show k = 0 by omega, pow_zero] at hk; exact hk) ▸
      addOrderOf_nsmul_eq_zero x
    exact hx0 (by simpa using h1)
  have hy_ne : p ^ (k - 1) • x ≠ 0 := fun hy0 ↦ by
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) (hk ▸ addOrderOf_dvd_of_nsmul_eq_zero hy0)
    have hlt := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk_pos zero_lt_one); omega
  exact hy_ne (hsoc _ (by rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel hk_pos, ← hk,
    addOrderOf_nsmul_eq_zero]) (by rw [map_nsmul, hfx, nsmul_zero]))

private lemma zmod_prime_pow_p_nsmul_eq_zero_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (a : ZMod (p ^ k)) :
    p • a = 0 ↔ ∃ c : ZMod p, a = ((c.val * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  refine ⟨fun ha ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · set n := a.val with hn
    have hdvd : p ^ k ∣ p * n := (ZMod.natCast_eq_zero_iff _ _).mp <| by
      rwa [Nat.cast_mul, hn, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    rw [hpk] at hdvd; obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
    have hq_lt : q < p := lt_of_mul_lt_mul_left (by
      have := a.val_lt; rwa [← hn, hq, hpk, mul_comm p (p ^ (k - 1))] at this) (Nat.zero_le _)
    exact ⟨(q : ZMod p), by
      rw [ZMod.val_natCast_of_lt hq_lt, mul_comm, ← hq, hn, ZMod.natCast_zmod_val]⟩
  · rw [hc, nsmul_eq_mul, ← Nat.cast_mul, show p * (c.val * p ^ (k - 1)) = p ^ k * c.val by
      rw [hpk]; ring, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private lemma piZModHom_injective_iff {G : Type*} [AddCommGroup G] {p m : ℕ} (hp : p.Prime)
    {h : Fin m → ℕ} (hpos : ∀ i, 1 ≤ h i) (g : ∀ i : Fin m, nsmulKerSubgroup G (p ^ h i)) :
    Function.Injective ((piZModHomEquiv fun i ↦ pow_pos hp.pos (h i)).symm g) ↔
      ∀ c : Fin m → ZMod p,
        (∑ i : Fin m, (c i).val • (powPredMulHom G p (h i) (hpos i) (g i)).val) = 0 → c = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : ∀ i, NeZero (p ^ h i) := fun i ↦ ⟨pow_ne_zero (h i) hp.ne_zero⟩
  let f := (piZModHomEquiv fun i ↦ pow_pos hp.pos (h i)).symm g
  have hval_eval (c : Fin m → ZMod p) :
      f (fun i ↦ (((c i).val * p ^ (h i - 1) : ℕ) : ZMod (p ^ h i))) =
        ∑ i : Fin m, (c i).val • (powPredMulHom G p (h i) (hpos i) (g i)).val := by
    change ∑ i : Fin m,
        ((((c i).val * p ^ (h i - 1) : ℕ) : ZMod (p ^ h i)).val) • (g i).val = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : (c i).val * p ^ (h i - 1) < p ^ h i := by
      calc (c i).val * p ^ (h i - 1) < p * p ^ (h i - 1) :=
            Nat.mul_lt_mul_of_pos_right (c i).val_lt (pow_pos hp.pos _)
        _ = p ^ h i := by rw [← pow_succ', Nat.sub_add_cancel (hpos i)]
    rw [ZMod.val_natCast_of_lt hlt, mul_nsmul']; rfl
  refine ⟨fun hfinj c hc ↦ ?_, fun hlin ↦ ?_⟩
  · have hx0 := hfinj ((hval_eval c).trans (hc.trans (map_zero f).symm))
    ext i
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp (congrFun hx0 i)
    have hphi : p ^ h i = p * p ^ (h i - 1) := by rw [← pow_succ', Nat.sub_add_cancel (hpos i)]
    exact (ZMod.val_eq_zero (c i)).mp (Nat.eq_zero_of_dvd_of_lt
      ((Nat.mul_dvd_mul_iff_right (pow_pos hp.pos (h i - 1))).mp (hphi ▸ hdvd)) (c i).val_lt)
  · have hP : IsAddPGroup p (∀ i : Fin m, ZMod (p ^ h i)) := fun x ↦
      ⟨Finset.univ.sup h, funext fun i ↦ by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := h) (Finset.mem_univ i))
        simp only [Pi.smul_apply, Pi.zero_apply]
        rw [hd, pow_add, mul_comm, mul_nsmul',
          show p ^ h i • x i = 0 from by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul],
          nsmul_zero]⟩
    refine injective_of_socle_injective hp hP fun x hpx hfx ↦ ?_
    choose c hc using fun i ↦
      (zmod_prime_pow_p_nsmul_eq_zero_iff hp (hpos i) (x i)).mp (congrFun hpx i)
    have hx_eq : x = fun i ↦ (((c i).val * p ^ (h i - 1) : ℕ) : ZMod (p ^ h i)) := funext hc
    rw [hx_eq, hlin c (by rw [← hval_eval c, ← hx_eq, hfx])]; ext i; simp

private lemma card_linearIndependent_chain {V : Type*} [AddCommGroup V] [Finite V] {p : ℕ}
    (hp : p.Prime) (hkill : ∀ x : V, p • x = 0) :
    ∀ {m : ℕ} (S : Fin m → AddSubgroup V), Monotone S →
      Nat.card {v : Fin m → V // (∀ i, v i ∈ S i) ∧
          ∀ c : Fin m → ZMod p, (∑ i : Fin m, (c i).val • v i) = 0 → c = 0} =
        ∏ i : Fin m, (Nat.card (S i) - p ^ i.val) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) V := AddCommGroup.zmodModule hkill
  have hsmul (c : ZMod p) (x : V) : c • x = c.val • x := by
    have hnat (n : ℕ) : (n : ZMod p) • x = n • x := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, ih, succ_nsmul]
    simpa [ZMod.natCast_zmod_val] using hnat c.val
  intro m; induction m with
  | zero =>
    intro S _
    have : Unique {v : Fin 0 → V // (∀ i, v i ∈ S i) ∧
        ∀ c : Fin 0 → ZMod p, (∑ i : Fin 0, (c i).val • v i) = 0 → c = 0} :=
      { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
        uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
    rw [Nat.card_unique]; simp
  | succ m ih =>
    intro S hS
    let S' : Fin m → AddSubgroup V := fun i ↦ S i.castSucc
    have hS' : Monotone S' := fun _ _ h ↦ hS (Fin.castSucc_le_castSucc_iff.mpr h)
    let linComb (v : Fin m → V) : (Fin m → ZMod p) →+ V :=
      { toFun := fun c ↦ ∑ i : Fin m, c i • v i
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib] }
    let P := {v : Fin m → V // (∀ i, v i ∈ S' i) ∧
      ∀ c : Fin m → ZMod p, (∑ i : Fin m, (c i).val • v i) = 0 → c = 0}
    let Q := {v : Fin (m + 1) → V // (∀ i, v i ∈ S i) ∧
      ∀ c : Fin (m + 1) → ZMod p, (∑ i : Fin (m + 1), (c i).val • v i) = 0 → c = 0}
    have hsplit (v : Fin (m + 1) → V) :
        ((∀ i, v i ∈ S i) ∧
          ∀ c : Fin (m + 1) → ZMod p, (∑ i : Fin (m + 1), (c i).val • v i) = 0 → c = 0) ↔
        ((∀ i, v i.castSucc ∈ S' i) ∧
          ∀ c : Fin m → ZMod p, (∑ i : Fin m, (c i).val • v i.castSucc) = 0 → c = 0) ∧
        (v (Fin.last m) ∈ S (Fin.last m) ∧
          v (Fin.last m) ∉ (linComb (v ∘ Fin.castSucc)).range) := by
      simp_rw [← hsmul]
      refine ⟨fun ⟨hmem, hv⟩ ↦ ?_, fun ⟨⟨hmem', hv'⟩, hlast_mem, hnot⟩ ↦ ?_⟩
      · refine ⟨⟨fun i ↦ hmem i.castSucc, fun c hc ↦ ?_⟩, hmem (Fin.last m), fun ⟨c, hc⟩ ↦ ?_⟩
        · have h0 := hv (Fin.lastCases (0 : ZMod p) c) (by
            rw [Fin.sum_univ_castSucc, Fin.lastCases_last, zero_smul, add_zero]
            simpa [Fin.lastCases_castSucc] using hc)
          ext i; simpa [Fin.lastCases_castSucc] using congrFun h0 i.castSucc
        · have h0 := hv (Fin.lastCases (-1 : ZMod p) c) (by
            rw [Fin.sum_univ_castSucc, Fin.lastCases_last, neg_smul, one_smul]
            simp_rw [Fin.lastCases_castSucc]
            rw [show (∑ i : Fin m, c i • v i.castSucc) = v (Fin.last m) from hc, add_neg_cancel])
          exact neg_ne_zero.mpr (one_ne_zero (α := ZMod p))
            (by simpa [Fin.lastCases_last] using congrFun h0 (Fin.last m))
      · refine ⟨fun i ↦ Fin.lastCases hlast_mem hmem' i, fun c hc ↦ ?_⟩
        rw [Fin.sum_univ_castSucc] at hc
        have hlast : c (Fin.last m) = 0 := by
          by_contra hne
          refine hnot ⟨fun i ↦ -(c (Fin.last m))⁻¹ * c i.castSucc, ?_⟩
          change (∑ i : Fin m, (-(c (Fin.last m))⁻¹ * c i.castSucc) • v i.castSucc) = v (Fin.last m)
          simp_rw [mul_smul, ← Finset.smul_sum]
          rw [eq_neg_of_add_eq_zero_left hc, smul_neg, neg_smul, neg_neg, ← mul_smul,
            inv_mul_cancel₀ hne, one_smul]
        have hpref := hv' (fun i ↦ c i.castSucc) (by simpa [hlast] using hc)
        ext i; exact Fin.lastCases hlast (fun j ↦ congrFun hpref j) i
    let eQ : Q ≃ (u : P) × {w : V // w ∈ S (Fin.last m) ∧ w ∉ (linComb u.val).range} :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨⟨v ∘ Fin.castSucc, ((hsplit v).mp hv).1⟩, ⟨v (Fin.last m), ((hsplit v).mp hv).2⟩⟩
        invFun := fun ⟨⟨v', hv'⟩, ⟨w, hw⟩⟩ ↦
          ⟨Fin.lastCases w v', (hsplit _).mpr
            ⟨by simpa [Function.comp_def, Fin.lastCases_castSucc] using hv',
             by simpa [Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last] using hw⟩⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| funext fun i ↦
          Fin.lastCases (by simp [Fin.lastCases_last]) (fun j ↦ by simp [Fin.lastCases_castSucc]) i
        right_inv := by
          rintro ⟨⟨v', hv'⟩, ⟨w, hw⟩⟩
          have h1 : (fun i : Fin m ↦ Fin.lastCases w v' i.castSucc) = v' :=
            funext fun _ ↦ Fin.lastCases_castSucc _
          refine Sigma.ext (Subtype.ext h1) ?_; dsimp only
          exact (Subtype.heq_iff_coe_eq (fun _ ↦ by
            change _ ∈ S (Fin.last m) ∧
              _ ∉ (linComb (fun i ↦ Fin.lastCases w v' i.castSucc)).range ↔ _; rw [h1])).mpr
            (show Fin.lastCases w v' (Fin.last m) = w from Fin.lastCases_last) }
    have hfiber (u : P) :
        Nat.card {w : V // w ∈ S (Fin.last m) ∧ w ∉ (linComb u.val).range} =
          Nat.card (S (Fin.last m)) - p ^ m := by
      have hinj : Function.Injective (linComb u.val) := (injective_iff_map_eq_zero _).mpr fun c hc ↦
        u.property.2 c (by simpa only [← hsmul] using show (∑ i, c i • u.val i) = 0 from hc)
      have hle : (linComb u.val).range ≤ S (Fin.last m) := by
        rintro _ ⟨c, rfl⟩; change (∑ i : Fin m, c i • u.val i) ∈ S (Fin.last m)
        exact AddSubgroup.sum_mem _ fun i _ ↦ by
          rw [hsmul]; exact AddSubgroup.nsmul_mem _ (hS (Fin.le_last i.castSucc) (u.property.1 i)) _
      have hcardR : Nat.card (linComb u.val).range = p ^ m := by
        rw [← Nat.card_congr (AddEquiv.ofBijective (linComb u.val).rangeRestrict
          ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
            (linComb u.val).rangeRestrict_surjective⟩).toEquiv, Nat.card_pi]; simp
      have hsum : Nat.card {w : V // w ∈ S (Fin.last m) ∧ w ∉ (linComb u.val).range} +
          Nat.card (linComb u.val).range = Nat.card (S (Fin.last m)) := by
        classical
        rw [← Nat.card_sum]
        exact Nat.card_congr
          { toFun := Sum.elim (fun w ↦ ⟨w.val, w.property.1⟩) (fun r ↦ ⟨r.val, hle r.property⟩)
            invFun := fun s ↦ if h : s.val ∈ (linComb u.val).range then .inr ⟨s.val, h⟩
              else .inl ⟨s.val, s.property, h⟩
            left_inv := fun x ↦ by
              cases x with | inl w => simp [w.property.2] | inr r => simp [r.property]
            right_inv := fun s ↦ by by_cases h : s.val ∈ (linComb u.val).range <;> simp [h] }
      omega
    classical
    let _ := Fintype.ofFinite P
    rw [show Nat.card Q =
        Nat.card ((u : P) × {w : V // w ∈ S (Fin.last m) ∧ w ∉ (linComb u.val).range})
      from Nat.card_congr eQ, Nat.card_sigma]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
      ih S' hS', Fin.prod_univ_castSucc]; rfl

private lemma card_preimage_eq_mul_of_fiber_card {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (P : β → Prop) (k : ℕ)
    (hf : ∀ b : β, P b → Nat.card {a : α // f a = b} = k) :
    Nat.card {a : α // P (f a)} = k * Nat.card {b : β // P b} := by
  classical
  let _ := Fintype.ofFinite {b : β // P b}
  let e : {a : α // P (f a)} ≃ (b : {b : β // P b}) × {a : α // f a = b.val} :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨⟨f a, ha⟩, ⟨a, rfl⟩⟩
      invFun := fun ⟨⟨_, hb⟩, ⟨a, hab⟩⟩ ↦ ⟨a, hab ▸ hb⟩
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, hab⟩⟩ ↦ by cases hab; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [fun b : {b : β // P b} ↦ hf b.val b.property, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

private lemma card_fiber_of_surjective_addMonoidHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (hφ : Function.Surjective φ) (b : B) :
    Nat.card {a : A // φ a = b} = Nat.card φ.ker := by
  obtain ⟨a₀, rfl⟩ := hφ b
  exact Nat.card_congr
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a - a₀, by rw [AddMonoidHom.mem_ker, map_sub, ha, sub_self]⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨k + a₀, by rw [map_add, AddMonoidHom.mem_ker.mp hk, zero_add]⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (sub_add_cancel a a₀)
      right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (add_sub_cancel_right k a₀) }

/-- **Exact count of injective homomorphisms from a prime-power abelian group**: for finite $G$,
prime $p$, and weakly decreasing $h_0 \ge \cdots \ge h_{m - 1} \ge 1$, the number of injective
homomorphisms $\prod_i \mathbb{Z}/p^{h_i}\mathbb{Z} \hookrightarrow G$ equals
$\prod_i |G[p^{h_i - 1}]| \cdot (p^{\mathrm{yehRankCount}(G, p, h_i)} - p^i)$. -/
theorem card_injective_hom_pi_zmod_prime_pow (G : Type*) [AddCommGroup G] [Finite G]
    {p m : ℕ} (hp : p.Prime) {h : Fin m → ℕ} (hh : Antitone h) (hpos : ∀ i, 1 ≤ h i) :
    Nat.card {f : (∀ i : Fin m, ZMod (p ^ h i)) →+ G // Function.Injective f} =
      ∏ i : Fin m,
        Nat.card (nsmulKerSubgroup G (p ^ (h i - 1))) *
          (p ^ yehRankCount G p (h i) - p ^ i.val) := by
  let V := AddSubgroup.torsionBy G (p : ℤ)
  have hkillV : ∀ x : V, p • x = 0 := fun x ↦
    Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.property)
  let S : Fin m → AddSubgroup V := fun i ↦ (ulmSubgroup G p (h i - 1)).addSubgroupOf V
  have hS_mono : Monotone S := fun i j hij _ hx ↦
    ulmSubgroup_antitone G p (Nat.sub_le_sub_right (hh hij) 1) hx
  let hS_equiv (i : Fin m) : ulmSubgroup G p (h i - 1) ≃+ S i :=
    { toFun := fun x ↦
        ⟨⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mpr (mem_ulmSubgroup_iff.mp x.property).2⟩,
        x.property⟩
      invFun := fun y ↦ ⟨y.val.val, y.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eHom := piZModHomEquiv (G := G) (d := fun i ↦ p ^ h i) fun i ↦ pow_pos hp.pos (h i)
  let ψ : (∀ i : Fin m, nsmulKerSubgroup G (p ^ h i)) → (Fin m → V) :=
    fun g i ↦ (hS_equiv i (powPredMulHom G p (h i) (hpos i) (g i))).val
  let P : (Fin m → V) → Prop := fun v ↦
    (∀ i, v i ∈ S i) ∧ ∀ c : Fin m → ZMod p, (∑ i : Fin m, (c i).val • v i) = 0 → c = 0
  have hinj_iff (g : ∀ i : Fin m, nsmulKerSubgroup G (p ^ h i)) :
      Function.Injective (eHom.symm g) ↔ P (ψ g) := by
    have hcoe (i : Fin m) : (ψ g i : G) = (powPredMulHom G p (h i) (hpos i) (g i)).val := rfl
    rw [piZModHom_injective_iff hp hpos g]
    refine ⟨fun h1 ↦ ⟨fun i ↦ (hS_equiv i _).property, fun c hc ↦ h1 c ?_⟩,
      fun ⟨_, h2⟩ c hc ↦ h2 c ?_⟩
    · have hv := congrArg V.subtype hc; rw [map_sum, map_zero] at hv
      simpa only [AddSubgroup.coe_subtype, map_nsmul, hcoe] using hv
    · exact Subtype.ext <| by
        change V.subtype (∑ i : Fin m, (c i).val • ψ g i) = V.subtype 0
        rw [map_sum, map_zero]; simpa only [AddSubgroup.coe_subtype, map_nsmul, hcoe] using hc
  have hcard_inj : Nat.card {f : (∀ i : Fin m, ZMod (p ^ h i)) →+ G // Function.Injective f} =
      Nat.card {g : ∀ i : Fin m, nsmulKerSubgroup G (p ^ h i) // P (ψ g)} :=
    Nat.card_congr
      { toFun := fun ⟨f, hf⟩ ↦ ⟨eHom f, (hinj_iff (eHom f)).mp (by rwa [eHom.symm_apply_apply])⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨eHom.symm g, (hinj_iff g).mpr hg⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (eHom.symm_apply_apply f)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (eHom.apply_symm_apply g) }
  have hfiber (v : Fin m → V) (hv : P v) :
      Nat.card {g : ∀ i : Fin m, nsmulKerSubgroup G (p ^ h i) // ψ g = v} =
        ∏ i : Fin m, Nat.card (nsmulKerSubgroup G (p ^ (h i - 1))) := by
    have heq : {g : ∀ i : Fin m, nsmulKerSubgroup G (p ^ h i) // ψ g = v} ≃
        ∀ i : Fin m, {x : nsmulKerSubgroup G (p ^ h i) //
          powPredMulHom G p (h i) (hpos i) x = (hS_equiv i).symm ⟨v i, hv.1 i⟩} :=
      { toFun := fun ⟨g, hg⟩ i ↦ ⟨g i, (hS_equiv i).injective <| Subtype.ext <| by
          simpa using congrFun hg i⟩
        invFun := fun f ↦ ⟨fun i ↦ (f i).val, funext fun i ↦ by
          change (hS_equiv i (powPredMulHom G p (h i) (hpos i) (f i).val)).val = v i
          rw [(f i).property, (hS_equiv i).apply_symm_apply]⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_pi]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [card_fiber_of_surjective_addMonoidHom _ (powPredMulHom_surjective G p (h i) (hpos i)),
      Nat.card_congr (powPredMulHomKerEquiv G p (h i) (hpos i)).toEquiv]
  rw [hcard_inj, card_preimage_eq_mul_of_fiber_card ψ P _ hfiber,
    card_linearIndependent_chain hp hkillV S hS_mono, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Nat.card_congr (hS_equiv i).toEquiv, card_ulmSubgroup_eq_pow_yehRankCount G hp (hpos i)]

/-- **Exact automorphism group order of a finite abelian $p$-group**: for prime $p$ and weakly
decreasing $h_0 \ge \cdots \ge h_{m - 1} \ge 1$, putting $H = \prod_i \mathbb{Z}/p^{h_i}\mathbb{Z}$,
$|\mathrm{Aut}(H)| = \prod_i |H[p^{h_i - 1}]| \cdot
(p^{\mathrm{yehRankCount}(H, p, h_i)} - p^i)$. -/
theorem card_addEquiv_pi_zmod_prime_pow {p m : ℕ} (hp : p.Prime) {h : Fin m → ℕ}
    (hh : Antitone h) (hpos : ∀ i, 1 ≤ h i) :
    Nat.card ((∀ i : Fin m, ZMod (p ^ h i)) ≃+ (∀ i : Fin m, ZMod (p ^ h i))) =
      ∏ i : Fin m,
        Nat.card (nsmulKerSubgroup (∀ j : Fin m, ZMod (p ^ h j)) (p ^ (h i - 1))) *
          (p ^ yehRankCount (∀ j : Fin m, ZMod (p ^ h j)) p (h i) - p ^ i.val) := by
  have : ∀ i, NeZero (p ^ h i) := fun i ↦ ⟨pow_ne_zero (h i) hp.ne_zero⟩
  let H := ∀ i : Fin m, ZMod (p ^ h i)
  have heq : (H ≃+ H) ≃ {f : H →+ H // Function.Injective f} :=
    { toFun := fun e ↦ ⟨e.toAddMonoidHom, e.injective⟩
      invFun := fun ⟨f, hf⟩ ↦ AddEquiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
      left_inv := fun _ ↦ AddEquiv.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (AddMonoidHom.ext fun _ ↦ rfl) }
  rw [Nat.card_congr heq]; exact card_injective_hom_pi_zmod_prime_pow H hp hh hpos

end InjectiveHomCount

/-! ### 3. Yeh's 1948 prime-power subgroup-counting theorem -/

section YehTheorem

/-- **Division-free Yeh identity in $\mathbb{N}$**: for finite $G$, prime $p$, and weakly decreasing
$h_0 \ge \cdots \ge h_{m - 1} \ge 1$, `isoSubgroupCount G H * |Aut(H)| = #Inj(H, G)` in explicit
product form. -/
theorem isoSubgroupCount_pi_zmod_prime_pow_mul_aut (G : Type*) [AddCommGroup G] [Finite G]
    {p m : ℕ} (hp : p.Prime) {h : Fin m → ℕ} (hh : Antitone h) (hpos : ∀ i, 1 ≤ h i) :
    isoSubgroupCount G (∀ i : Fin m, ZMod (p ^ h i)) *
        ∏ i : Fin m,
          Nat.card (nsmulKerSubgroup (∀ j : Fin m, ZMod (p ^ h j)) (p ^ (h i - 1))) *
            (p ^ yehRankCount (∀ j : Fin m, ZMod (p ^ h j)) p (h i) - p ^ i.val) =
      ∏ i : Fin m,
        Nat.card (nsmulKerSubgroup G (p ^ (h i - 1))) *
          (p ^ yehRankCount G p (h i) - p ^ i.val) := by
  rw [← card_addEquiv_pi_zmod_prime_pow hp hh hpos,
    isoSubgroupCount_mul_card_aut_eq_card_injective_hom,
    card_injective_hom_pi_zmod_prime_pow G hp hh hpos]

/-- Flattened exponent tuple `Fin (∑ μ, mult μ) → ℕ` associated with $r$ blocks `(b, mult)`. -/
def yehBlockExponents {r : ℕ} (b mult : Fin r → ℕ) : Fin (∑ μ : Fin r, mult μ) → ℕ :=
  fun i ↦ b (finSigmaFinEquiv.symm i).1

theorem yehBlockExponents_def {r : ℕ} (b mult : Fin r → ℕ) :
    yehBlockExponents b mult = fun i ↦ b (finSigmaFinEquiv.symm i).1 := (rfl)

@[simp, grind =] theorem yehBlockExponents_finSigmaFinEquiv {r : ℕ} (b mult : Fin r → ℕ)
    (x : (μ : Fin r) × Fin (mult μ)) :
    yehBlockExponents b mult (finSigmaFinEquiv x) = b x.1 := by simp [yehBlockExponents_def]

/-- The integer prime-power exponent in Yeh's 1948 subgroup-counting formula for ambient exponents
$k : \mathrm{Fin}\,\eta \to \mathbb{N}$ and subgroup block data `(b, mult)`. -/
def yehExponent {η r : ℕ} (k : Fin η → ℕ) (b mult : Fin r → ℕ) : ℤ :=
  let h := yehBlockExponents b mult
  (∑ i : Fin (∑ μ : Fin r, mult μ),
    ((η : ℤ) - (yehThreshold k (h i) : ℤ) + 1 - 2 * ((i.val : ℤ) + 1)) * ((h i : ℤ) - 1)) +
  ((∑ μ : Fin r, (mult μ : ℤ) ^ 2) - ((∑ μ : Fin r, mult μ : ℕ) : ℤ) ^ 2) / 2 +
  ∑ i : Fin (∑ μ : Fin r, mult μ),
    ∑ j ∈ Finset.univ.filter (fun j : Fin η ↦ k j < h i), (k j : ℤ)

theorem yehExponent_def {η r : ℕ} (k : Fin η → ℕ) (b mult : Fin r → ℕ) :
    yehExponent k b mult =
      (∑ i : Fin (∑ μ : Fin r, mult μ),
        ((η : ℤ) - (yehThreshold k (yehBlockExponents b mult i) : ℤ) + 1 -
          2 * ((i.val : ℤ) + 1)) * ((yehBlockExponents b mult i : ℤ) - 1)) +
      ((∑ μ : Fin r, (mult μ : ℤ) ^ 2) - ((∑ μ : Fin r, mult μ : ℕ) : ℤ) ^ 2) / 2 +
      ∑ i : Fin (∑ μ : Fin r, mult μ),
        ∑ j ∈ Finset.univ.filter (fun j : Fin η ↦ k j < yehBlockExponents b mult i),
          (k j : ℤ) := (rfl)

private lemma sum_fin_castLE_eq_filter {r : ℕ} (mult : Fin r → ℕ) (t : Fin r) :
    ∑ a : Fin t, mult (Fin.castLE t.isLt.le a) =
      ∑ μ ∈ Finset.univ.filter (fun μ : Fin r ↦ μ < t), mult μ :=
  Finset.sum_nbij (fun a ↦ Fin.castLE t.isLt.le a)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr a.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun μ hμ ↦ ⟨⟨μ.val, Fin.lt_def.mp (Finset.mem_filter.mp hμ).2⟩,
      Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma finSigmaFinEquiv_fst_mono {r : ℕ} {mult : Fin r → ℕ} :
    Monotone (fun i : Fin (∑ μ : Fin r, mult μ) ↦ (finSigmaFinEquiv.symm i).1) := by
  intro i₁ i₂ hle; by_contra hgt; push Not at hgt
  set x₁ := finSigmaFinEquiv.symm i₁; set x₂ := finSigmaFinEquiv.symm i₂
  have h1 : (finSigmaFinEquiv x₂ : ℕ) < (finSigmaFinEquiv x₁ : ℕ) := by
    rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, sum_fin_castLE_eq_filter,
      sum_fin_castLE_eq_filter]
    have hsub : insert x₂.1 (Finset.univ.filter fun μ : Fin r ↦ μ < x₂.1) ⊆
        Finset.univ.filter fun μ : Fin r ↦ μ < x₁.1 := fun μ hμ ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
      exact hμ.elim (· ▸ hgt) (fun hlt ↦ lt_trans hlt hgt)
    have hle' : (∑ μ ∈ Finset.univ.filter (fun μ : Fin r ↦ μ < x₂.1), mult μ) + mult x₂.1 ≤
        ∑ μ ∈ Finset.univ.filter (fun μ : Fin r ↦ μ < x₁.1), mult μ := by
      rw [add_comm, ← Finset.sum_insert (by simp : x₂.1 ∉ _)]
      exact Finset.sum_le_sum_of_subset hsub
    have := x₂.2.isLt; omega
  rw [finSigmaFinEquiv.apply_symm_apply, finSigmaFinEquiv.apply_symm_apply] at h1
  exact not_lt_of_ge hle h1

private def blocksPiAddEquiv {r : ℕ} (b mult : Fin r → ℕ) (p : ℕ) :
    (∀ μ : Fin r, Fin (mult μ) → ZMod (p ^ b μ)) ≃+
      (∀ i : Fin (∑ μ : Fin r, mult μ), ZMod (p ^ yehBlockExponents b mult i)) where
  toFun f i := f (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2
  invFun g μ j := by
    have h := g (finSigmaFinEquiv ⟨μ, j⟩); rwa [yehBlockExponents_finSigmaFinEquiv] at h
  left_inv f := by
    ext μ j; dsimp only
    exact (show ∀ (x : (ν : Fin r) × Fin (mult ν)) (hx : x = ⟨μ, j⟩),
      cast (congrArg (fun n ↦ ZMod (p ^ n)) (congrArg (fun y ↦ b y.1) hx)) (f x.1 x.2) = f μ j
      by rintro x rfl; rfl) _ (finSigmaFinEquiv.symm_apply_apply ⟨μ, j⟩)
  right_inv g := by
    ext i; dsimp only
    exact (show ∀ (j : Fin (∑ μ : Fin r, mult μ)) (hj : j = i),
      cast (congrArg (fun n ↦ ZMod (p ^ n)) (congrArg (yehBlockExponents b mult) hj)) (g j) = g i
      by rintro j rfl; rfl) _ (finSigmaFinEquiv.apply_symm_apply i)
  map_add' _ _ := rfl

private lemma card_nsmulKerSubgroup_pi_zmod_prime_pow {ι : Type*} [Fintype ι] {p a : ℕ}
    (hp : p.Prime) (k : ι → ℕ) :
    Nat.card (nsmulKerSubgroup (∀ j : ι, ZMod (p ^ k j)) (p ^ a)) =
      p ^ ∑ j : ι, min a (k j) := by
  have : ∀ j, NeZero (p ^ k j) := fun j ↦ ⟨pow_ne_zero (k j) hp.ne_zero⟩
  have hpi : nsmulKerSubgroup (∀ j : ι, ZMod (p ^ k j)) (p ^ a) ≃+
      ∀ j : ι, nsmulKerSubgroup (ZMod (p ^ k j)) (p ^ a) :=
    { toFun := fun x j ↦ ⟨x.val j, mem_nsmulKerSubgroup_iff.mpr
        (congrFun (mem_nsmulKerSubgroup_iff.mp x.property) j)⟩
      invFun := fun f ↦ ⟨fun j ↦ (f j).val, mem_nsmulKerSubgroup_iff.mpr
        (funext fun j ↦ mem_nsmulKerSubgroup_iff.mp (f j).property)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  rw [Nat.card_congr hpi.toEquiv, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [nsmulKerSubgroup_def, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]
  rcases le_total a (k j) with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]

private lemma sum_min_pred_eq {η : ℕ} (k : Fin η → ℕ) {e : ℕ} (he : 1 ≤ e) :
    ∑ j : Fin η, min (e - 1) (k j) =
      (η - yehThreshold k e) * (e - 1) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin η ↦ k j < e), k j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin η ↦ k j < e), add_comm]
  congr 1
  · rw [Finset.sum_congr rfl fun j hj ↦ min_eq_left (by
        have := not_lt.mp (Finset.mem_filter.mp hj).2; omega), Finset.sum_const, smul_eq_mul]
    congr 1
    have htot := card_filter_add_not (Finset.univ : Finset (Fin η)) (fun j ↦ k j < e)
    rw [Finset.card_univ, Fintype.card_fin] at htot; rw [yehThreshold_def]; omega
  · exact Finset.sum_congr rfl fun j hj ↦ min_eq_right (by
      have := (Finset.mem_filter.mp hj).2; omega)

private lemma two_mul_sum_min_self_pred_int {r : ℕ} {b mult : Fin r → ℕ} (hb : StrictAnti b)
    (hb_pos : ∀ μ, 1 ≤ b μ) :
    let m := ∑ μ : Fin r, mult μ
    let h := yehBlockExponents b mult
    2 * (∑ i : Fin m, ∑ j : Fin m, ((min (h i - 1) (h j) : ℕ) : ℤ)) =
      2 * (∑ i : Fin m, (2 * (i.val : ℤ) + 1) * ((h i : ℤ) - 1)) +
        ((m : ℤ) ^ 2 - ∑ μ : Fin r, (mult μ : ℤ) ^ 2) := by
  intro m h
  have ha : Antitone h := fun _ _ hle ↦ hb.antitone (finSigmaFinEquiv_fst_mono hle)
  have hpos : ∀ i : Fin m, 1 ≤ h i := fun i ↦ hb_pos _
  have hsymm (i j : Fin m) :
      ((min (h i - 1) (h j) : ℕ) : ℤ) + ((min (h j - 1) (h i) : ℕ) : ℤ) =
        2 * (h (max i j) : ℤ) - 1 - if h i = h j then 1 else 0 := by
    have hi := hpos i; have hj := hpos j
    rcases le_total i j with hij | hji
    · have := ha hij; rw [max_eq_right hij]; split_ifs <;> omega
    · have := ha hji; rw [max_eq_left hji]; split_ifs <;> omega
  have h2 : 2 * (∑ i : Fin m, ∑ j : Fin m, ((min (h i - 1) (h j) : ℕ) : ℤ)) =
      ∑ i : Fin m, ∑ j : Fin m,
        (((min (h i - 1) (h j) : ℕ) : ℤ) + ((min (h j - 1) (h i) : ℕ) : ℤ)) := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j : Fin m ↦ ((min (h j - 1) (h i) : ℕ) : ℤ)), two_mul]
  have hmax : ∑ i : Fin m, ∑ j : Fin m, (h (max i j) : ℤ) =
      ∑ i : Fin m, (2 * (i.val : ℤ) + 1) * (h i : ℤ) := by
    have hsp (i j : Fin m) : (h (max i j) : ℤ) =
        (if j ≤ i then (h i : ℤ) else 0) + (if i < j then (h j : ℤ) else 0) := by
      by_cases hji : j ≤ i
      · simp [hji, not_lt.mpr hji]
      · have hij := not_le.mp hji; simp [hji, hij, max_eq_right hij.le]
    simp_rw [hsp, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j : Fin m ↦ if i < j then (h j : ℤ) else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, show (Finset.univ.filter fun j : Fin m ↦ j ≤ i) = Finset.Iic i by
        ext; simp, Finset.sum_const, Fin.card_Iic, ← Finset.sum_filter,
      show (Finset.univ.filter fun j : Fin m ↦ j < i) = Finset.Iio i by ext; simp,
      Finset.sum_const, Fin.card_Iio]; ring
  have hodd : ∑ i : Fin m, (2 * (i.val : ℤ) + 1) = (m : ℤ) ^ 2 := by
    clear hb hb_pos ha hpos hsymm h2 hmax
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; simp_rw [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring
  have hsame : ∑ i : Fin m, ∑ j : Fin m, (if h i = h j then (1 : ℤ) else 0) =
      ∑ μ : Fin r, (mult μ : ℤ) ^ 2 := by
    rw [← Fintype.sum_equiv finSigmaFinEquiv _
      (fun i : Fin m ↦ ∑ j : Fin m, if h i = h j then (1 : ℤ) else 0) (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hinner (x : Fin (mult μ)) :
        (∑ j : Fin m, if h (finSigmaFinEquiv ⟨μ, x⟩) = h j then (1 : ℤ) else 0) = (mult μ : ℤ) := by
      rw [← Fintype.sum_equiv finSigmaFinEquiv _
        (fun j : Fin m ↦ if h (finSigmaFinEquiv ⟨μ, x⟩) = h j then (1 : ℤ) else 0) (fun _ ↦ rfl),
        Fintype.sum_sigma]; dsimp only [h]
      simp_rw [yehBlockExponents_finSigmaFinEquiv, hb.injective.eq_iff, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single μ (fun ν _ hne ↦ by simp [hne.symm]) (by simp)]; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
  rw [h2]; simp_rw [hsymm, Finset.sum_sub_distrib, ← Finset.mul_sum, hmax, hsame]
  have hconst : ∑ _i : Fin m, ∑ _j : Fin m, (1 : ℤ) = (m : ℤ) ^ 2 := by simp [sq]
  have hexpand : ∑ i : Fin m, (2 * (i.val : ℤ) + 1) * ((h i : ℤ) - 1) =
      (∑ i : Fin m, (2 * (i.val : ℤ) + 1) * (h i : ℤ)) - (m : ℤ) ^ 2 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hodd]
  rw [hconst, hexpand]; ring

private lemma yehExponent_eq_sub_sum_min {η r : ℕ} (k : Fin η → ℕ) {b mult : Fin r → ℕ}
    (hb : StrictAnti b) (hb_pos : ∀ μ, 1 ≤ b μ) :
    let m := ∑ μ : Fin r, mult μ
    let h := yehBlockExponents b mult
    ((∑ i : Fin m, ∑ j : Fin η, min (h i - 1) (k j) : ℕ) : ℤ) -
        ((∑ i : Fin m, ∑ j : Fin m, min (h i - 1) (h j) : ℕ) : ℤ) =
      yehExponent k b mult := by
  intro m h
  have hpos : ∀ i : Fin m, 1 ≤ h i := fun i ↦ hb_pos _
  have hnum : (∑ i : Fin m, ∑ j : Fin η, ((min (h i - 1) (k j) : ℕ) : ℤ)) =
      (∑ i : Fin m, ((η : ℤ) - (yehThreshold k (h i) : ℤ)) * ((h i : ℤ) - 1)) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin η ↦ k j < h i), (k j : ℤ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Nat.cast_sum, sum_min_pred_eq k (hpos i)]; push_cast
    rw [Nat.cast_sub (yehThreshold_le k (h i)), Nat.cast_sub (hpos i), Nat.cast_one]
  have h2 := two_mul_sum_min_self_pred_int (mult := mult) hb hb_pos
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ ((∑ μ : Fin r, (mult μ : ℤ) ^ 2) - (m : ℤ) ^ 2) :=
    ⟨(∑ i : Fin m, (2 * (i.val : ℤ) + 1) * ((h i : ℤ) - 1)) -
      ∑ i : Fin m, ∑ j : Fin m, ((min (h i - 1) (h j) : ℕ) : ℤ), by linarith⟩
  have hdiv : ((∑ μ : Fin r, (mult μ : ℤ) ^ 2) - ((∑ μ : Fin r, mult μ : ℕ) : ℤ) ^ 2) / 2 = q := by
    rw [show (∑ μ : Fin r, mult μ) = m from rfl, hq, Int.mul_ediv_cancel_left _ (by decide)]
  rw [Nat.cast_sum, Nat.cast_sum]; simp_rw [Nat.cast_sum]; rw [hnum, yehExponent_def, hdiv]
  have hsub : (∑ i : Fin m, ((η : ℤ) - (yehThreshold k (h i) : ℤ)) * ((h i : ℤ) - 1)) -
      (∑ i : Fin m, (2 * (i.val : ℤ) + 1) * ((h i : ℤ) - 1)) =
      ∑ i : Fin m, ((η : ℤ) - (yehThreshold k (h i) : ℤ) + 1 - 2 * ((i.val : ℤ) + 1)) *
        ((h i : ℤ) - 1) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma prod_aut_factors_blocks {p r : ℕ} (hp : p.Prime) {b mult : Fin r → ℕ}
    (hb : StrictAnti b) (hb_pos : ∀ μ, 1 ≤ b μ) :
    let m := ∑ μ : Fin r, mult μ
    let h := yehBlockExponents b mult
    (∏ i : Fin m, (p ^ yehRankCount (∀ j : Fin m, ZMod (p ^ h j)) p (h i) - p ^ i.val)) =
      (∏ i : Fin m, p ^ i.val) * ∏ μ : Fin r, ∏ ν ∈ Finset.Icc 1 (mult μ), (p ^ ν - 1) := by
  intro m h
  have hrank (x : (μ : Fin r) × Fin (mult μ)) :
      yehRankCount (∀ j : Fin m, ZMod (p ^ h j)) p (h (finSigmaFinEquiv x)) =
        (∑ μ ∈ Finset.univ.filter (fun μ : Fin r ↦ μ < x.1), mult μ) + mult x.1 := by
    have hpos_x : 1 ≤ h (finSigmaFinEquiv x) := hb_pos _
    rw [yehRankCount_pi_zmod_prime_pow hp h hpos_x]
    have hbij : (Finset.univ.filter fun j : Fin m ↦ h (finSigmaFinEquiv x) ≤ h j).card =
        (Finset.univ.filter fun y : (μ : Fin r) × Fin (mult μ) ↦ y.1 ≤ x.1).card :=
      Finset.card_bij (fun j _ ↦ finSigmaFinEquiv.symm j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2
          rw [show h (finSigmaFinEquiv x) = b x.1 from
            yehBlockExponents_finSigmaFinEquiv b mult x] at this
          exact hb.le_iff_ge.mp this⟩)
        (fun _ _ _ _ heq ↦ finSigmaFinEquiv.symm.injective heq)
        (fun y hy ↦ ⟨finSigmaFinEquiv y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [h]
          rw [yehBlockExponents_finSigmaFinEquiv, yehBlockExponents_finSigmaFinEquiv]
          exact hb.antitone (Finset.mem_filter.mp hy).2⟩, finSigmaFinEquiv.symm_apply_apply y⟩)
    rw [hbij, show (Finset.univ.filter fun y : (μ : Fin r) × Fin (mult μ) ↦ y.1 ≤ x.1) =
        (Finset.univ.filter fun μ : Fin r ↦ μ ≤ x.1).sigma (fun _ ↦ Finset.univ) by
          ext ⟨_, _⟩; simp, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [show Finset.univ.filter (fun μ : Fin r ↦ μ ≤ x.1) =
        insert x.1 (Finset.univ.filter fun μ : Fin r ↦ μ < x.1) by ext μ; simp [le_iff_eq_or_lt],
      Finset.sum_insert (by simp), add_comm]
  rw [← Fintype.prod_equiv finSigmaFinEquiv _
    (fun i ↦ p ^ yehRankCount (∀ j : Fin m, ZMod (p ^ h j)) p (h i) - p ^ i.val) (fun _ ↦ rfl),
    ← Fintype.prod_equiv finSigmaFinEquiv _ (fun i : Fin m ↦ p ^ i.val) (fun _ ↦ rfl)]
  have hfac (x : (μ : Fin r) × Fin (mult μ)) :
      p ^ yehRankCount (∀ j : Fin m, ZMod (p ^ h j)) p (h (finSigmaFinEquiv x)) -
          p ^ (finSigmaFinEquiv x : ℕ) =
        p ^ (finSigmaFinEquiv x : ℕ) * (p ^ (mult x.1 - x.2.val) - 1) := by
    have hsum : (finSigmaFinEquiv x : ℕ) + (mult x.1 - x.2.val) =
        yehRankCount (∀ j : Fin m, ZMod (p ^ h j)) p (h (finSigmaFinEquiv x)) := by
      rw [hrank x, finSigmaFinEquiv_apply, sum_fin_castLE_eq_filter]; have := x.2.isLt; omega
    rw [← hsum, pow_add, Nat.mul_sub, mul_one]
  simp_rw [hfac, Finset.prod_mul_distrib]; congr 1; rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun μ _ ↦ Finset.prod_nbij (fun j : Fin (mult μ) ↦ mult μ - j.val)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by have := j.isLt; omega, Nat.sub_le _ _⟩)
    (fun j₁ _ j₂ _ heq ↦ Fin.ext (by dsimp only at heq; have := j₁.isLt; have := j₂.isLt; omega))
    (fun ν hν ↦ by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hν)
      exact ⟨⟨mult μ - ν, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

private lemma exists_eq_of_monotone_le {m : ℕ} {t : Fin m → ℕ} (ht : Monotone t)
    (hlt : ∃ i : Fin m, t i ≤ i.val) : ∃ i₀ : Fin m, t i₀ = i₀.val := by
  classical
  have hex : ∃ n : ℕ, ∃ h : n < m, t ⟨n, h⟩ ≤ n := let ⟨i, hi⟩ := hlt; ⟨i.val, i.isLt, hi⟩
  set n₀ := Nat.find hex; obtain ⟨hn₀, hle₀⟩ := Nat.find_spec hex
  refine ⟨⟨n₀, hn₀⟩, le_antisymm hle₀ ?_⟩
  rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
  · simp [h0]
  · have hprev := Nat.find_min hex (Nat.sub_lt hpos zero_lt_one); push Not at hprev
    have hgt : n₀ - 1 < t ⟨n₀ - 1, by omega⟩ := hprev (by omega)
    have hmono : t ⟨n₀ - 1, by omega⟩ ≤ t ⟨n₀, hn₀⟩ :=
      ht (show (⟨n₀ - 1, by omega⟩ : Fin m) ≤ ⟨n₀, hn₀⟩ by simp [Fin.le_def])
    dsimp only; omega

/-- **Yeh's 1948 prime-power subgroup-counting theorem**: let $p$ be prime,
$G \simeq_+ \prod_{j = 0}^{\eta - 1} \mathbb{Z}/p^{k_j}\mathbb{Z}$, and
$H \simeq_+ \prod_{\mu = 0}^{r - 1} (\mathbb{Z}/p^{b_\mu}\mathbb{Z})^{m_\mu}$ with strictly
decreasing positive block exponents $b_0 > \cdots > b_{r - 1} \ge 1$. Writing
$h = \mathrm{yehBlockExponents}(b, m)$,
$$N(G, H) = p^{\mathrm{yehExponent}(k, b, m)} \cdot
\frac{\prod_{i = 0}^{m - 1} (p^{\eta - \nu_i - i} - 1)}
     {\prod_{\mu = 0}^{r - 1} \prod_{\nu = 1}^{m_\mu} (p^\nu - 1)}.$$ -/
theorem yeh_isoSubgroupCount_eq_real {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {p η r : ℕ} (hp : p.Prime) {k : Fin η → ℕ} {b mult : Fin r → ℕ}
    (hb : StrictAnti b) (hb_pos : ∀ μ, 1 ≤ b μ)
    (eG : G ≃+ ∀ j : Fin η, ZMod (p ^ k j))
    (eH : H ≃+ ∀ μ : Fin r, Fin (mult μ) → ZMod (p ^ b μ)) :
    (isoSubgroupCount G H : ℝ) =
      (p : ℝ) ^ yehExponent k b mult *
        (∏ i : Fin (∑ μ : Fin r, mult μ),
          ((p : ℝ) ^ ((η : ℤ) - (yehThreshold k (yehBlockExponents b mult i) : ℤ) - (i.val : ℤ))
            - 1)) /
        (∏ μ : Fin r, ∏ ν ∈ Finset.Icc 1 (mult μ), ((p : ℝ) ^ ν - 1)) := by
  have : ∀ j, NeZero (p ^ k j) := fun j ↦ ⟨pow_ne_zero (k j) hp.ne_zero⟩
  set m := ∑ μ : Fin r, mult μ; set h := yehBlockExponents b mult
  have ha : Antitone h := fun _ _ hle ↦ hb.antitone (finSigmaFinEquiv_fst_mono hle)
  have hpos : ∀ i : Fin m, 1 ≤ h i := fun i ↦ hb_pos _
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hden_pos : (0 : ℝ) < ∏ μ : Fin r, ∏ ν ∈ Finset.Icc 1 (mult μ), ((p : ℝ) ^ ν - 1) :=
    Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun ν hν ↦
      sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hp.one_lt)
        (by have := (Finset.mem_Icc.mp hν).1; omega))
  rw [isoSubgroupCount_congr eG (eH.trans (blocksPiAddEquiv b mult p))]
  set G' := ∀ j : Fin η, ZMod (p ^ k j); set H' := ∀ i : Fin m, ZMod (p ^ h i)
  have hnat := isoSubgroupCount_pi_zmod_prime_pow_mul_aut G' hp ha hpos
  have hrankG (i : Fin m) : yehRankCount G' p (h i) + yehThreshold k (h i) = η :=
    yehRankCount_pi_zmod_prime_pow_add_yehThreshold hp k (hpos i)
  by_cases hall : ∀ i : Fin m, i.val < yehRankCount G' p (h i)
  · have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    simp only [Nat.cast_mul, Finset.prod_mul_distrib, Nat.cast_prod] at hcast
    have hL1 : (∏ i : Fin m, (Nat.card (nsmulKerSubgroup H' (p ^ (h i - 1))) : ℝ)) =
        (p : ℝ) ^ (∑ i : Fin m, ∑ j : Fin m, min (h i - 1) (h j)) := by
      simp_rw [H', card_nsmulKerSubgroup_pi_zmod_prime_pow hp, Nat.cast_pow,
        Finset.prod_pow_eq_pow_sum]
    have hR1 : (∏ i : Fin m, (Nat.card (nsmulKerSubgroup G' (p ^ (h i - 1))) : ℝ)) =
        (p : ℝ) ^ (∑ i : Fin m, ∑ j : Fin η, min (h i - 1) (k j)) := by
      simp_rw [G', card_nsmulKerSubgroup_pi_zmod_prime_pow hp, Nat.cast_pow,
        Finset.prod_pow_eq_pow_sum]
    have hL2 : (∏ i : Fin m, ((p ^ yehRankCount H' p (h i) - p ^ i.val : ℕ) : ℝ)) =
        (∏ i : Fin m, (p : ℝ) ^ i.val) *
          ∏ μ : Fin r, ∏ ν ∈ Finset.Icc 1 (mult μ), ((p : ℝ) ^ ν - 1) := by
      rw [← Nat.cast_prod, prod_aut_factors_blocks hp hb hb_pos]
      simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
      congr 1; refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun ν _ ↦ ?_
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one]
    have hR2 : (∏ i : Fin m, ((p ^ yehRankCount G' p (h i) - p ^ i.val : ℕ) : ℝ)) =
        (∏ i : Fin m, (p : ℝ) ^ i.val) * ∏ i : Fin m,
          ((p : ℝ) ^ ((η : ℤ) - (yehThreshold k (h i) : ℤ) - (i.val : ℤ)) - 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hlt := hall i; have hsum := hrankG i
      rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos hlt.le),
        show ((η : ℤ) - (yehThreshold k (h i) : ℤ) - (i.val : ℤ)) =
          ((yehRankCount G' p (h i) - i.val : ℕ) : ℤ) by omega,
        zpow_natCast, mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le,
        Nat.cast_pow, Nat.cast_pow]
    have hpow_rel : (p : ℝ) ^ (∑ i : Fin m, ∑ j : Fin η, min (h i - 1) (k j)) =
        (p : ℝ) ^ yehExponent k b mult *
          (p : ℝ) ^ (∑ i : Fin m, ∑ j : Fin m, min (h i - 1) (h j)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp_pos.ne',
        ← yehExponent_eq_sub_sum_min k hb hb_pos, sub_add_cancel]
    rw [hL1, hL2, hR1, hR2, hpow_rel] at hcast
    set A := (p : ℝ) ^ (∑ i : Fin m, ∑ j : Fin m, min (h i - 1) (h j))
    set B := ∏ i : Fin m, (p : ℝ) ^ i.val
    rw [eq_div_iff hden_pos.ne']
    refine mul_right_cancel₀ (mul_pos (pow_pos hp_pos _)
      (Finset.prod_pos fun i _ ↦ pow_pos hp_pos i.val) : 0 < A * B).ne' ?_
    calc _ = (isoSubgroupCount G' H' : ℝ) * (A * (B * _)) := by ring
      _ = _ := hcast
      _ = _ := by ring
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := exists_eq_of_monotone_le
      (fun _ _ hle ↦ yehRankCount_le_of_le G' hp (hpos _) (ha hle)) hall
    have haut_pos : 0 < ∏ i : Fin m,
        Nat.card (nsmulKerSubgroup H' (p ^ (h i - 1))) *
          (p ^ yehRankCount H' p (h i) - p ^ i.val) := by
      rw [← card_addEquiv_pi_zmod_prime_pow hp ha hpos]
      have : ∀ i, NeZero (p ^ h i) := fun i ↦ ⟨pow_ne_zero (h i) hp.ne_zero⟩
      have : Finite (H' ≃+ H') := Finite.of_injective _ DFunLike.coe_injective
      have : Nonempty (H' ≃+ H') := ⟨AddEquiv.refl H'⟩; exact Nat.card_pos
    have hR0 : ∏ i : Fin m,
        Nat.card (nsmulKerSubgroup G' (p ^ (h i - 1))) *
          (p ^ yehRankCount G' p (h i) - p ^ i.val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, Nat.sub_self, mul_zero])
    have hcnt0 : isoSubgroupCount G' H' = 0 := by
      rw [hR0] at hnat; exact (Nat.mul_eq_zero.mp hnat).resolve_right haut_pos.ne'
    have hprod0 : ∏ i : Fin m,
        ((p : ℝ) ^ ((η : ℤ) - (yehThreshold k (h i) : ℤ) - (i.val : ℤ)) - 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        have := hrankG i₀
        rw [show (η : ℤ) - (yehThreshold k (h i₀) : ℤ) - (i₀.val : ℤ) = 0 by omega,
          zpow_zero, sub_self])
    rw [hcnt0, Nat.cast_zero, hprod0, mul_zero, zero_div]

/-- **Yeh's 1948 theorem in ascending-type prefix-sum form**: when $k$ is `Monotone`, the ambient
inner sum in `yehExponent` reduces to the index-prefix sum $\sum_{j < \nu_i} k_j$. -/
theorem yeh_isoSubgroupCount_monotone_eq_real {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {p η r : ℕ} (hp : p.Prime) {k : Fin η → ℕ} (hk : Monotone k) {b mult : Fin r → ℕ}
    (hb : StrictAnti b) (hb_pos : ∀ μ, 1 ≤ b μ)
    (eG : G ≃+ ∀ j : Fin η, ZMod (p ^ k j))
    (eH : H ≃+ ∀ μ : Fin r, Fin (mult μ) → ZMod (p ^ b μ)) :
    (isoSubgroupCount G H : ℝ) =
      (p : ℝ) ^ (
        (∑ i : Fin (∑ μ : Fin r, mult μ),
          ((η : ℤ) - (yehThreshold k (yehBlockExponents b mult i) : ℤ) + 1 -
            2 * ((i.val : ℤ) + 1)) * ((yehBlockExponents b mult i : ℤ) - 1)) +
        ((∑ μ : Fin r, (mult μ : ℤ) ^ 2) - ((∑ μ : Fin r, mult μ : ℕ) : ℤ) ^ 2) / 2 +
        ∑ i : Fin (∑ μ : Fin r, mult μ),
          ∑ j ∈ Finset.univ.filter
              (fun j : Fin η ↦ j.val < yehThreshold k (yehBlockExponents b mult i)),
            (k j : ℤ)) *
        (∏ i : Fin (∑ μ : Fin r, mult μ),
          ((p : ℝ) ^ ((η : ℤ) - (yehThreshold k (yehBlockExponents b mult i) : ℤ) - (i.val : ℤ))
            - 1)) /
        (∏ μ : Fin r, ∏ ν ∈ Finset.Icc 1 (mult μ), ((p : ℝ) ^ ν - 1)) := by
  rw [yeh_isoSubgroupCount_eq_real hp hb hb_pos eG eH, yehExponent_def]
  have hfil (x : ℕ) :
      Finset.univ.filter (fun j : Fin η ↦ k j < x) =
        Finset.univ.filter (fun j : Fin η ↦ j.val < yehThreshold k x) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (lt_yehThreshold_iff_of_monotone hk x j).symm
  simp_rw [hfil]

end YehTheorem

/-! ### 4. Homocyclic specialization and quotient ratio bounds -/

section HomocyclicRatioBounds

/-- **Exact homocyclic prime-power subgroup-counting identity in $\mathbb{N}$**: for finite $G$,
prime $p$, $e \ge 1$, and $M \in \mathbb{N}$,
`zmodPowSubgroupCount G (p ^ e) M * (p ^ ((e - 1) * M * M) * ∏ i < M, (p^M - p^i))` equals
`|G[p^{e-1}]|^M * ∏ i < M, (p^{yehRankCount G p e} - p^i)`. -/
theorem zmodPowSubgroupCount_prime_pow_mul_denom (G : Type*) [AddCommGroup G] [Finite G]
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (M : ℕ) :
    zmodPowSubgroupCount G (p ^ e) M *
        (p ^ ((e - 1) * M * M) * ∏ i : Fin M, (p ^ M - p ^ i.val)) =
      (Nat.card (nsmulKerSubgroup G (p ^ (e - 1)))) ^ M *
        ∏ i : Fin M, (p ^ yehRankCount G p e - p ^ i.val) := by
  rw [zmodPowSubgroupCount_def]
  have h := isoSubgroupCount_pi_zmod_prime_pow_mul_aut G hp (h := fun _ : Fin M ↦ e)
    antitone_const (fun _ ↦ he)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h
  have hL : (∏ _i : Fin M,
      Nat.card (nsmulKerSubgroup (∀ _j : Fin M, ZMod (p ^ e)) (p ^ (e - 1)))) =
      p ^ ((e - 1) * M * M) := by
    simp_rw [card_nsmulKerSubgroup_pi_zmod_prime_pow hp, min_eq_left (Nat.sub_le e 1),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]; congr 1; ring
  have hR : (∏ _i : Fin M, Nat.card (nsmulKerSubgroup G (p ^ (e - 1)))) =
      (Nat.card (nsmulKerSubgroup G (p ^ (e - 1)))) ^ M := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrank : yehRankCount (∀ _j : Fin M, ZMod (p ^ e)) p e = M := by
    rw [yehRankCount_pi_zmod_prime_pow hp _ he]; simp
  rwa [hL, hR, hrank] at h

/-- **Prime-power homocyclic subgroup lower bound**: for finite $G$ annihilated by $p^e$ ($p$ prime,
$e \ge 1$) with $N_M(G, p^e) > 0$, $|G|^M \le (p^e)^{M^2} \cdot N_M(G, p^e)$. -/
theorem zmodPowSubgroupCount_prime_pow_lower_bound (G : Type*) [AddCommGroup G] [Finite G]
    {p e M : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hkill : ∀ x : G, p ^ e • x = 0)
    (hpos : 0 < zmodPowSubgroupCount G (p ^ e) M) :
    (Nat.card G) ^ M ≤ (p ^ e) ^ (M * M) * zmodPowSubgroupCount G (p ^ e) M := by
  set t := yehRankCount G p e; set K := (Nat.card (nsmulKerSubgroup G (p ^ (e - 1)))) ^ M
  set D := p ^ ((e - 1) * M * M) * ∏ i : Fin M, (p ^ M - p ^ i.val)
  have hD_pos : 0 < D := mul_pos (pow_pos hp.pos _)
    (Finset.prod_pos fun i _ ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.one_lt i.isLt))
  have hmul := zmodPowSubgroupCount_prime_pow_mul_denom G hp he M
  have hMt : M ≤ t := by
    by_contra hlt; push Not at hlt
    have h0 : ∏ i : Fin M, (p ^ t - p ^ i.val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨t, hlt⟩ : Fin M)) (Nat.sub_self _)
    rw [h0, mul_zero] at hmul
    exact absurd ((Nat.mul_eq_zero.mp hmul).resolve_right hD_pos.ne') hpos.ne'
  have hG_card : Nat.card G = Nat.card (nsmulKerSubgroup G (p ^ (e - 1))) * p ^ t := by
    rw [← card_nsmulKerSubgroup_pow_eq_mul_pow_yehRankCount G hp he,
      show nsmulKerSubgroup G (p ^ e) = ⊤ by ext x; simp [hkill x], AddSubgroup.card_top]
  have hprod_le : (p ^ (t - M)) ^ M * ∏ i : Fin M, (p ^ M - p ^ i.val) ≤
      ∏ i : Fin M, (p ^ t - p ^ i.val) := by
    rw [show (p ^ (t - M)) ^ M = ∏ _i : Fin M, p ^ (t - M) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    calc p ^ (t - M) * (p ^ M - p ^ i.val)
        = p ^ t - p ^ (t - M + i.val) := by
          rw [Nat.mul_sub, ← pow_add, ← pow_add, Nat.sub_add_cancel hMt]
      _ ≤ p ^ t - p ^ i.val := Nat.sub_le_sub_left (Nat.pow_le_pow_right hp.pos (by omega)) _
  have hexp_eq : t * M + (e - 1) * M * M = e * (M * M) + (t - M) * M := by
    have h1 : (e - 1) * M * M + M * M = e * (M * M) := by
      rw [show (e - 1) * M * M + M * M = (e - 1 + 1) * (M * M) by ring, Nat.sub_add_cancel he]
    have h2 : (t - M) * M + M * M = t * M := by rw [← add_mul, Nat.sub_add_cancel hMt]
    omega
  refine Nat.le_of_mul_le_mul_right ?_ hD_pos
  calc (Nat.card G) ^ M * D
      = K * (p ^ (t * M + (e - 1) * M * M) * ∏ i : Fin M, (p ^ M - p ^ i.val)) := by
          rw [hG_card, mul_pow, ← pow_mul, pow_add]; dsimp only [K, D]; ring
    _ = (p ^ e) ^ (M * M) * (K * ((p ^ (t - M)) ^ M * ∏ i : Fin M, (p ^ M - p ^ i.val))) := by
          rw [hexp_eq, pow_add, ← pow_mul, ← pow_mul]; ring
    _ ≤ (p ^ e) ^ (M * M) * (K * ∏ i : Fin M, (p ^ t - p ^ i.val)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod_le)
    _ = (p ^ e) ^ (M * M) * zmodPowSubgroupCount G (p ^ e) M * D := by rw [← hmul, ← mul_assoc]

/-- The explicit positive lower-bound constant $c_1(n, M) = n^{-M^2}$ for homocyclic subgroup
counting in finite abelian groups annihilated by $n$. -/
noncomputable def zmodPowSubgroupLowerConst (n M : ℕ) : ℝ := ((n : ℝ) ^ (M * M))⁻¹

theorem zmodPowSubgroupLowerConst_def (n M : ℕ) :
    zmodPowSubgroupLowerConst n M = ((n : ℝ) ^ (M * M))⁻¹ := (rfl)

@[simp] theorem zmodPowSubgroupLowerConst_zero_right (n : ℕ) :
    zmodPowSubgroupLowerConst n 0 = 1 := by simp [zmodPowSubgroupLowerConst_def]

@[simp] theorem zmodPowSubgroupLowerConst_one_left (M : ℕ) :
    zmodPowSubgroupLowerConst 1 M = 1 := by simp [zmodPowSubgroupLowerConst_def]

/-- Positivity of `zmodPowSubgroupLowerConst n M` for every $n > 0$ and $M \in \mathbb{N}$. -/
theorem zmodPowSubgroupLowerConst_pos {n : ℕ} (hn : 0 < n) (M : ℕ) :
    0 < zmodPowSubgroupLowerConst n M := by
  rw [zmodPowSubgroupLowerConst_def]; exact inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hn) _)

private lemma card_eq_prod_primaryComponent_primeFactors {G : Type*} [AddCommGroup G] [Finite G]
    {n : ℕ} (hn : 0 < n) (hG : ∀ x : G, n • x = 0) :
    Nat.card G = ∏ p ∈ n.primeFactors, Nat.card (primaryComponent G p) := by
  have hsub : (Nat.card G).primeFactors ⊆ n.primeFactors := fun p hp ↦ by
    have hp_prime := Nat.prime_of_mem_primeFactors hp; have : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p (Nat.dvd_of_mem_primeFactors hp)
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hG x), hn.ne'⟩
  calc Nat.card G
      = ∏ p ∈ (Nat.card G).primeFactors, p ^ (Nat.card G).factorization p :=
          Nat.prod_primeFactors_pow_factorization (n := Nat.card G) Nat.card_pos.ne'
    _ = ∏ p ∈ (Nat.card G).primeFactors, Nat.card (primaryComponent G p) :=
          Finset.prod_congr rfl fun p hp ↦
            (TauCeti.AddCommGroup.natCard_primaryComponent G
              (Nat.prime_of_mem_primeFactors hp)).symm
    _ = ∏ p ∈ n.primeFactors, Nat.card (primaryComponent G p) := by
          refine Finset.prod_subset hsub fun p hpn hpg ↦ ?_
          have hp_prime := Nat.prime_of_mem_primeFactors hpn
          rw [primaryComponent_eq_bot_of_not_dvd hp_prime fun hdvd ↦
            hpg (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, Nat.card_pos.ne'⟩), AddSubgroup.card_bot]

/-- **Global homocyclic subgroup lower bound ($\mathbb{N}$ form)**: for finite $G$ annihilated by
$n > 0$ with $N_M(G, n) > 0$, $|G|^M \le n^{M^2} \cdot N_M(G, n)$. -/
theorem zmodPowSubgroupCount_lower_bound_nat (G : Type*) [AddCommGroup G] [Finite G]
    {n M : ℕ} (hn : 0 < n) (hG : ∀ x : G, n • x = 0)
    (hpos : 0 < zmodPowSubgroupCount G n M) :
    (Nat.card G) ^ M ≤ n ^ (M * M) * zmodPowSubgroupCount G n M := by
  rw [zmodPowSubgroupCount_eq_prod_primeFactors G hn M] at hpos ⊢
  rw [card_eq_prod_primaryComponent_primeFactors hn hG, ← Finset.prod_pow,
    show n ^ (M * M) = ∏ p ∈ n.primeFactors, (p ^ n.factorization p) ^ (M * M) by
      rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hn.ne'],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  exact zmodPowSubgroupCount_prime_pow_lower_bound (primaryComponent G p) hp_prime
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)))
    (fun x ↦ Subtype.ext <| TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent
      (Nat.coprime_ordCompl hp_prime hn.ne')
      (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hG x.val) x.property)
    (Nat.pos_of_ne_zero fun h0 ↦ hpos.ne' (Finset.prod_eq_zero hp h0))

/-- **Global homocyclic subgroup lower bound ($\mathbb{R}$ form)**: for finite $G$ annihilated by
$n > 0$ with $N_M(G, n) > 0$, $c_1(n, M)\,|G|^M \le N_M(G, n)$. -/
theorem zmodPowSubgroupCount_lower_bound (G : Type*) [AddCommGroup G] [Finite G]
    {n M : ℕ} (hn : 0 < n) (hG : ∀ x : G, n • x = 0)
    (hpos : 0 < zmodPowSubgroupCount G n M) :
    zmodPowSubgroupLowerConst n M * (Nat.card G : ℝ) ^ M ≤
      (zmodPowSubgroupCount G n M : ℝ) := by
  rw [zmodPowSubgroupLowerConst_def, inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) _)]
  exact_mod_cast zmodPowSubgroupCount_lower_bound_nat G hn hG hpos

/-- **Universal homocyclic subgroup upper bound**: for finite $G$, $n > 0$, and $M \in \mathbb{N}$,
$N_M(G, n) \le |G|^M$. -/
theorem zmodPowSubgroupCount_le_card_pow (G : Type*) [AddCommGroup G] [Finite G]
    {n : ℕ} (hn : 0 < n) (M : ℕ) :
    zmodPowSubgroupCount G n M ≤ (Nat.card G) ^ M := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite ((Fin M → ZMod n) →+ G) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite ((Fin M → ZMod n) ≃+ (Fin M → ZMod n)) :=
    Finite.of_injective _ DFunLike.coe_injective
  have haut : 1 ≤ Nat.card ((Fin M → ZMod n) ≃+ (Fin M → ZMod n)) := by
    have : Nonempty ((Fin M → ZMod n) ≃+ (Fin M → ZMod n)) := ⟨AddEquiv.refl _⟩; exact Nat.card_pos
  let e := piZModHomEquiv (G := G) (d := fun _ : Fin M ↦ n) (fun _ ↦ hn)
  have hinj_le :
      Nat.card {f : (Fin M → ZMod n) →+ G // Function.Injective f} ≤ (Nat.card G) ^ M :=
    (Nat.card_le_card_of_injective (α := {f : (Fin M → ZMod n) →+ G // Function.Injective f})
      Subtype.val Subtype.val_injective).trans <|
      (Nat.card_le_card_of_injective (fun f i ↦ (e f i).val) fun _ _ h ↦
        e.injective (funext fun i ↦ Subtype.ext (congrFun h i))).trans_eq
        (by rw [Nat.card_fun, Nat.card_fin])
  rw [zmodPowSubgroupCount_def]
  calc isoSubgroupCount G (Fin M → ZMod n)
      ≤ isoSubgroupCount G (Fin M → ZMod n) * Nat.card ((Fin M → ZMod n) ≃+ (Fin M → ZMod n)) :=
          Nat.le_mul_of_pos_right _ haut
    _ = Nat.card {f : (Fin M → ZMod n) →+ G // Function.Injective f} :=
          isoSubgroupCount_mul_card_aut_eq_card_injective_hom G (Fin M → ZMod n)
    _ ≤ (Nat.card G) ^ M := hinj_le

/-- **Quotient homocyclic subgroup upper bound**: for finite $G$, $C \le G$, $n > 0$, and
$M \in \mathbb{N}$, $N_M(G / C, n) \le |G|^M$. -/
theorem zmodPowSubgroupCount_quotient_le_card_pow (G : Type*) [AddCommGroup G] [Finite G]
    (C : AddSubgroup G) {n : ℕ} (hn : 0 < n) (M : ℕ) :
    zmodPowSubgroupCount (G ⧸ C) n M ≤ (Nat.card G) ^ M := by
  have hle : Nat.card (G ⧸ C) ≤ Nat.card G := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C]
    exact Nat.le_mul_of_pos_right _ Nat.card_pos
  exact (zmodPowSubgroupCount_le_card_pow (G ⧸ C) hn M).trans (Nat.pow_le_pow_left hle M)

/-- **Homocyclic quotient ratio bound ($\mathbb{N}$ form)**: for finite $G$ annihilated by $n > 0$,
$M \ge 1$ with $N_M(G, n) > 0$, and $C \le G$,
$|G| \cdot N_{M - 1}(G / C, n) \le n^{M^2} \cdot N_M(G, n)$. -/
theorem zmodPowSubgroupCount_quotient_ratio_bound_nat (G : Type*) [AddCommGroup G] [Finite G]
    {n M : ℕ} (hn : 0 < n) (hG : ∀ x : G, n • x = 0) (hM : 1 ≤ M)
    (hpos : 0 < zmodPowSubgroupCount G n M) (C : AddSubgroup G) :
    Nat.card G * zmodPowSubgroupCount (G ⧸ C) n (M - 1) ≤
      n ^ (M * M) * zmodPowSubgroupCount G n M :=
  calc Nat.card G * zmodPowSubgroupCount (G ⧸ C) n (M - 1)
      ≤ Nat.card G * (Nat.card G) ^ (M - 1) :=
          Nat.mul_le_mul_left _ (zmodPowSubgroupCount_quotient_le_card_pow G C hn (M - 1))
    _ = (Nat.card G) ^ M := by rw [← pow_succ', Nat.sub_add_cancel hM]
    _ ≤ n ^ (M * M) * zmodPowSubgroupCount G n M :=
          zmodPowSubgroupCount_lower_bound_nat G hn hG hpos

/-- **Homocyclic quotient ratio bound ($\mathbb{R}$ form)**: for finite $G$ annihilated by $n > 0$,
$M \ge 1$ with $N_M(G, n) > 0$, and $C \le G$,
$c_1(n, M)\,|G|\,N_{M - 1}(G / C, n) \le N_M(G, n)$ with $c_1(n, M) = n^{-M^2} > 0$. -/
theorem zmodPowSubgroupCount_quotient_ratio_bound (G : Type*) [AddCommGroup G] [Finite G]
    {n M : ℕ} (hn : 0 < n) (hG : ∀ x : G, n • x = 0) (hM : 1 ≤ M)
    (hpos : 0 < zmodPowSubgroupCount G n M) (C : AddSubgroup G) :
    zmodPowSubgroupLowerConst n M * (Nat.card G : ℝ) *
        (zmodPowSubgroupCount (G ⧸ C) n (M - 1) : ℝ) ≤
      (zmodPowSubgroupCount G n M : ℝ) := by
  rw [zmodPowSubgroupLowerConst_def, mul_assoc, inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) _)]
  exact_mod_cast zmodPowSubgroupCount_quotient_ratio_bound_nat G hn hG hM hpos C

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

private def zmodFourProdZModTwoEquiv :
    (ZMod 4 × ZMod 2) ≃+ ∀ j : Fin 2, ZMod (2 ^ (![2, 1] j)) where
  toFun x j := match j with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv _ := funext fun j ↦ match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  map_add' _ _ := funext fun j ↦ match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Concrete `[Nontrivial]` witness: $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ has
exactly $3$ subgroups isomorphic to $\mathbb{Z}/2\mathbb{Z}$. -/
theorem isoSubgroupCount_zmod_four_prod_zmod_two_zmod_two :
    isoSubgroupCount (ZMod 4 × ZMod 2) (ZMod 2) = 3 := by
  have hmul := zmodPowSubgroupCount_prime_pow_mul_denom (ZMod 4 × ZMod 2) Nat.prime_two
    (e := 1) le_rfl 1
  have hrank : yehRankCount (ZMod 4 × ZMod 2) 2 1 = 2 := by
    rw [yehRankCount_congr zmodFourProdZModTwoEquiv,
      yehRankCount_pi_zmod_prime_pow Nat.prime_two ![2, 1] le_rfl]; decide
  rw [hrank, zmodPowSubgroupCount_def,
    isoSubgroupCount_congr (AddEquiv.refl _) (AddEquiv.funUnique (Fin 1) (ZMod (2 ^ 1)))] at hmul
  simpa using hmul

/-- Concrete `[Nontrivial]` witness: $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ has
exactly $2$ subgroups isomorphic to $\mathbb{Z}/4\mathbb{Z}$. -/
theorem isoSubgroupCount_zmod_four_prod_zmod_two_zmod_four :
    isoSubgroupCount (ZMod 4 × ZMod 2) (ZMod 4) = 2 := by
  have hmul := zmodPowSubgroupCount_prime_pow_mul_denom (ZMod 4 × ZMod 2) Nat.prime_two
    (e := 2) (by decide) 1
  have hrank : yehRankCount (ZMod 4 × ZMod 2) 2 2 = 1 := by
    rw [yehRankCount_congr zmodFourProdZModTwoEquiv,
      yehRankCount_pi_zmod_prime_pow Nat.prime_two ![2, 1] (by decide)]; decide
  have hker : Nat.card (nsmulKerSubgroup (ZMod 4 × ZMod 2) (2 ^ 1)) = 4 := by
    rw [Nat.card_congr (zmodFourProdZModTwoEquiv.nsmulKerSubgroupCongr (2 ^ 1)).toEquiv,
      card_nsmulKerSubgroup_pi_zmod_prime_pow Nat.prime_two ![2, 1]]; decide
  rw [hrank, zmodPowSubgroupCount_def,
    isoSubgroupCount_congr (AddEquiv.refl _) (AddEquiv.funUnique (Fin 1) (ZMod (2 ^ 2)))] at hmul
  rw [show 2 - 1 = 1 from rfl, hker] at hmul
  simp only [pow_one, mul_one, pow_zero, Fin.prod_univ_one, Fin.val_zero, Nat.reducePow] at hmul
  omega

/-- Concrete `[Nontrivial]` witness: $(\mathbb{Z}/2\mathbb{Z})^3$ has exactly $7$ subgroups
isomorphic to $(\mathbb{Z}/2\mathbb{Z})^2$ (the $7$ planes in $\mathbb{F}_2^3$). -/
theorem zmodPowSubgroupCount_fin_three_zmod_two :
    zmodPowSubgroupCount (Fin 3 → ZMod 2) 2 2 = 7 := by
  have hmul := zmodPowSubgroupCount_prime_pow_mul_denom (Fin 3 → ZMod 2) Nat.prime_two
    (e := 1) le_rfl 2
  have hrank : yehRankCount (Fin 3 → ZMod 2) 2 1 = 3 := by
    rw [yehRankCount_congr (AddEquiv.piCongrRight fun _ : Fin 3 ↦
        (ZMod.ringEquivCongr (by decide : 2 = 2 ^ 1)).toAddEquiv),
      yehRankCount_pi_zmod_prime_pow Nat.prime_two (fun _ : Fin 3 ↦ 1) le_rfl]; decide
  rw [hrank] at hmul
  simp only [Nat.sub_self, zero_mul, pow_zero, one_mul, Fin.prod_univ_two, Fin.val_zero,
    Fin.val_one, pow_one, nsmulKerSubgroup_one, AddSubgroup.card_bot, one_pow] at hmul
  omega

end HomocyclicRatioBounds

end AddCommGroup

end
