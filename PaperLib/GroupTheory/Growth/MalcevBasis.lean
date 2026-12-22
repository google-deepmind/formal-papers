module

public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank
public import PaperLib.GroupTheory.QuotientGroup.Saturation

import PaperLib.GroupTheory.Nilpotent.Gruenberg
import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness

/-!
# Malcev Bases from the Isolator Filtration

For any finitely generated torsion-free nilpotent group $G$ of nilpotency class at most $r$, this
module constructs a Malcev coordinate system (`MalcevBasis G r`) refining the isolator filtration
of the lower central series, with nondecreasing weights $1 \le w_i \le r$ summing to the
Bass–Guivarc'h degree $D_{\mathrm{BG}}(G, r)$ and an explicit coordinate bijection
`evalProd : (Fin dim → ℤ) ≃ G`.

## References

* P. Hall, *The Edmonton Notes on Nilpotent Groups*, Queen Mary College Mathematics Notes, 1957.
* A. I. Mal'cev, "On a class of homogeneous spaces", *Izv. Akad. Nauk SSSR Ser. Mat.* **13**
  (1949), 9–32.
-/

public section

open scoped commutatorElement

namespace PaperLib.GroupTheory.Growth

/-! ### 1. Malcev Basis from the Isolator Filtration -/

section MalcevBasisConstruction

private def isoFilt (G : Type*) [Group G] (k : ℕ) : Subgroup G :=
  (Group.lowerCentralSeriesOne G k).isolator

private lemma isoFilt_antitone {G : Type*} [Group G] [Group.IsLocallyNilpotent G] :
    Antitone (isoFilt G) := fun _ _ hmn _ hx ↦
  let ⟨e, he, hxe⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hx
  Subgroup.mem_isolator_iff_exists_pow_mem.mpr
    ⟨e, he, Group.lowerCentralSeriesOne_antitone G hmn hxe⟩

private lemma commutator_isoFilt_le {G : Type*} [Group G] [Group.IsLocallyNilpotent G] (i j : ℕ) :
    ⁅isoFilt G i, isoFilt G j⁆ ≤ isoFilt G (i + j) := by
  rw [Subgroup.commutator_le]; intro x hx y hy; set N := isoFilt G (i + j)
  have : N.Normal :=
    Subgroup.instNormalIsolatorOfIsLocallyNilpotent (Group.lowerCentralSeriesOne G (i + j))
  have : IsMulTorsionFree (G ⧸ N) := QuotientGroup.isMulTorsionFree_iff_powSaturated.mpr
    (Group.lowerCentralSeriesOne G (i + j)).powSaturated_isolator
  obtain ⟨a, ha, hxa⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hx
  obtain ⟨b, hb, hyb⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hy
  let π := QuotientGroup.mk' N
  have hπ_ab : Commute (π x ^ a) (π y ^ b) := commutatorElement_eq_one_iff_commute.mp <| by
    rw [← map_pow, ← map_pow, ← map_commutatorElement, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact (Group.lowerCentralSeriesOne G (i + j)).le_isolator <|
      Group.commutator_lowerCentralSeriesOne_le G i j (Subgroup.commutator_mem_commutator hxa hyb)
  exact (QuotientGroup.eq_one_iff ⁅x, y⁆).mp <| (map_commutatorElement π x y).trans <|
    commutatorElement_eq_one_iff_commute.mpr <|
      (Group.commute_of_commute_pow_of_isLocallyNilpotent ha
        (Group.commute_of_commute_pow_of_isLocallyNilpotent hb hπ_ab).symm).symm

private lemma list_prod_finRange {M : Type*} [CommMonoid M] (n : ℕ) (g : Fin n → M) :
    ((List.finRange n).map g).prod = ∏ j : Fin n, g j := by
  rw [← Fin.prod_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma exists_isoFilt_quotient_equiv {G : Type*} [Group G] [Group.FG G] [Group.IsNilpotent G]
    {k : ℕ} (hk : 1 ≤ k) :
    have : ((isoFilt G (k + 1)).subgroupOf (isoFilt G k)).Normal :=
      (Subgroup.instNormalIsolatorOfIsLocallyNilpotent
        (Group.lowerCentralSeriesOne G (k + 1))).subgroupOf _
    Nonempty ((↥(isoFilt G k) ⧸ (isoFilt G (k + 1)).subgroupOf (isoFilt G k)) ≃*
      (Fin (Group.lowerCentralFactorRank G k) → Multiplicative ℤ)) := by
  have : (isoFilt G (k + 1)).Normal :=
    Subgroup.instNormalIsolatorOfIsLocallyNilpotent (Group.lowerCentralSeriesOne G (k + 1))
  let K := (isoFilt G (k + 1)).subgroupOf (isoFilt G k); let Qk := ↥(isoFilt G k) ⧸ K
  let _ : CommGroup Qk :=
    { (inferInstance : Group Qk) with
      mul_comm := by
        rintro ⟨x⟩ ⟨y⟩; apply QuotientGroup.eq.mpr
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
        simpa [commutatorElement_def, mul_assoc] using isoFilt_antitone (by omega)
          (commutator_isoFilt_le k k
            (Subgroup.commutator_mem_commutator (inv_mem y.property) (inv_mem x.property))) }
  have : Group.FG ↥(isoFilt G k) := (Group.fg_iff_subgroup_fg (isoFilt G k)).mpr <|
    Subgroup.wellFoundedGT_iff_forall_fg.mp Subgroup.wellFoundedGT_of_fg_of_isNilpotent _
  have : Group.FG Qk := Group.fg_of_surjective (QuotientGroup.mk'_surjective K)
  have htfQk : IsMulTorsionFree Qk :=
    Group.isMulTorsionFree_iff_pow_eq_one.mpr fun m hm q hqm ↦
      QuotientGroup.induction_on q (fun x hx ↦ by
        have h1 : (QuotientGroup.mk (x ^ m) : ↥(isoFilt G k) ⧸ K) = 1 := by
          rw [QuotientGroup.mk_pow]; exact hx
        have hxpow : x.val ^ m ∈ isoFilt G (k + 1) := by
          simpa [K, Subgroup.mem_subgroupOf] using (QuotientGroup.eq_one_iff (x ^ m)).mp h1
        exact (QuotientGroup.eq_one_iff x).mpr
          (((Group.lowerCentralSeriesOne G (k + 1)).powSaturated_isolator hxpow).resolve_left
            hm.ne')) hqm
  let _ : CommGroup (Group.LowerCentralFactor G k) := Group.commGroupLowerCentralFactor G k
  let φ : Group.LowerCentralFactor G k →* Qk :=
    QuotientGroup.lift
      ((Group.lowerCentralSeriesOne G (k + 1)).subgroupOf (Group.lowerCentralSeriesOne G k))
      { toFun := fun x ↦ QuotientGroup.mk ⟨x.val,
          (Group.lowerCentralSeriesOne G k).le_isolator x.property⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      fun _ hx ↦ (QuotientGroup.eq_one_iff _).mpr
        ((Group.lowerCentralSeriesOne G (k + 1)).le_isolator hx)
  have : Group.FG (Group.LowerCentralFactor G k) := Group.fg_lowerCentralFactor G hk
  obtain ⟨Tor, _, _, ⟨eL⟩⟩ :=
    Group.exists_mulEquiv_pi_int_prod_finite (Group.LowerCentralFactor G k)
  let ι : (Fin (Group.lowerCentralFactorRank G k) → Multiplicative ℤ) →* Qk :=
    φ.comp (eL.symm.toMonoidHom.comp (MonoidHom.inl _ _))
  have hι_inj : Function.Injective ι := (injective_iff_map_eq_one ι).mpr fun f hf ↦ by
    obtain ⟨⟨x, hx⟩, hwx⟩ := QuotientGroup.mk_surjective (eL.symm (f, 1))
    have hmem : x ∈ isoFilt G (k + 1) := (QuotientGroup.eq_one_iff
      (⟨x, (Group.lowerCentralSeriesOne G k).le_isolator hx⟩ : ↥(isoFilt G k))).mp <| by
        change φ (QuotientGroup.mk ⟨x, hx⟩) = 1; rw [hwx]; exact hf
    obtain ⟨m, hm, hxm⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hmem
    have hwpow : (eL.symm (f, 1)) ^ m = 1 := by
      rw [← hwx, ← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hxm
    ext i
    have hfi : (f i) ^ m = 1 := by
      have h1 := congrArg (fun p ↦ p.1 i) (congrArg eL hwpow)
      rw [map_pow, MulEquiv.apply_symm_apply, map_one] at h1
      exact h1
    exact (show m = 0 ∨ f i = 1 by
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd hfi).resolve_left hm.ne'
  have hfin_coker : Finite (Qk ⧸ ι.range) := by
    have : Group.FG (Qk ⧸ ι.range) :=
      Group.fg_of_surjective (QuotientGroup.mk'_surjective ι.range)
    refine (Group.finite_iff_mulTorsionFreeRank_eq_zero (Qk ⧸ ι.range)).mpr <|
      AddCommGroup.torsionFreeRank_eq_zero_of_isAddTorsion fun a ↦ ?_
    obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m, hm, hxm⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp x.property
    let w : Group.LowerCentralFactor G k := QuotientGroup.mk ⟨x.val ^ m, hxm⟩
    have hqm : (QuotientGroup.mk x : Qk) ^ m = φ w := by
      rw [← QuotientGroup.mk_pow]; exact congrArg QuotientGroup.mk (Subtype.ext (by simp))
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨m * Nat.card Tor, Nat.mul_pos hm Nat.card_pos, Additive.toMul.injective ?_⟩
    rw [toMul_nsmul, toMul_zero, ← hq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_mul,
      hqm, ← map_pow]
    refine ⟨(eL w).1 ^ Nat.card Tor, ?_⟩
    change φ (eL.symm ((eL w).1 ^ Nat.card Tor, 1)) = φ (w ^ Nat.card Tor)
    congr 1; apply eL.injective; rw [MulEquiv.apply_symm_apply, map_pow]
    exact Prod.ext rfl pow_card_eq_one'.symm
  have hrk : Group.mulTorsionFreeRank Qk = Group.lowerCentralFactorRank G k := by
    rw [← Group.mulTorsionFreeRank_eq_of_injective_of_finite_quotient ι hι_inj,
      Group.mulTorsionFreeRank_pi_multiplicative_int]
  obtain ⟨T, _, _, ⟨eQ⟩⟩ := Group.exists_mulEquiv_pi_int_prod_finite Qk; rw [hrk] at eQ
  have hT1 (t : T) : t = 1 := by
    have hpow : (eQ.symm (1, t)) ^ Nat.card T = 1 := by
      rw [← map_pow, show ((1 : Fin (Group.lowerCentralFactorRank G k) → Multiplicative ℤ), t) ^
        Nat.card T = 1 from Prod.ext (one_pow _) pow_card_eq_one', map_one]
    exact congrArg Prod.snd (eQ.symm.injective <|
      (Group.isMulTorsionFree_iff_pow_eq_one.mp htfQk (Nat.card T) Nat.card_pos _ hpow).trans
        (map_one eQ.symm).symm)
  exact ⟨eQ.trans
    { toFun := Prod.fst, invFun := fun f ↦ (f, 1)
      left_inv := fun ⟨_, t⟩ ↦ Prod.ext rfl (hT1 t).symm, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }⟩

/-- Ordered product `∏_{i : Fin m} gen i ^ e i` in increasing index order. -/
@[expose] def evalOrdered {G : Type*} [Group G] {m : ℕ} (gen : Fin m → G) (e : Fin m → ℤ) : G :=
  ((List.finRange m).map fun i ↦ gen i ^ e i).prod

lemma evalOrdered_def {G : Type*} [Group G] {m : ℕ} (gen : Fin m → G) (e : Fin m → ℤ) :
    evalOrdered gen e = ((List.finRange m).map fun i ↦ gen i ^ e i).prod := rfl

lemma evalOrdered_zero {G : Type*} [Group G] {m : ℕ} (gen : Fin m → G) :
    evalOrdered gen 0 = 1 := by
  dsimp only [evalOrdered]
  have hmap : ((List.finRange m).map fun i ↦ gen i ^ (0 : Fin m → ℤ) i) =
      List.replicate m (1 : G) := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp
  rw [hmap, List.prod_replicate, one_pow]

lemma evalOrdered_succ {G : Type*} [Group G] {m : ℕ} (gen : Fin (m + 1) → G)
    (e : Fin (m + 1) → ℤ) :
    evalOrdered gen e = gen 0 ^ e 0 * evalOrdered (Fin.tail gen) (Fin.tail e) := by
  dsimp only [evalOrdered]
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

lemma evalOrdered_single {G : Type*} [Group G] {m : ℕ} (gen : Fin m → G) (j : Fin m) (z : ℤ) :
    evalOrdered gen (Function.update 0 j z) = gen j ^ z := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [evalOrdered_succ]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · have htail : Fin.tail (Function.update (0 : Fin (m + 1) → ℤ) 0 z) = 0 := by
        ext i; simp [Fin.tail]
      rw [htail, evalOrdered_zero, mul_one, Function.update_self]
    · have h0 : Function.update (0 : Fin (m + 1) → ℤ) j'.succ z 0 = 0 := by
        exact Function.update_of_ne (Fin.succ_ne_zero j').symm z 0
      have htail : Fin.tail (Function.update (0 : Fin (m + 1) → ℤ) j'.succ z) =
          Function.update (0 : Fin m → ℤ) j' z := by
        ext i
        by_cases hi : i = j'
        · subst hi; simp [Fin.tail]
        · simp [Fin.tail, Fin.succ_inj, hi]
      rw [h0, zpow_zero, one_mul, htail, ih (Fin.tail gen) j']
      rfl

/-- A Malcev coordinate system on a group `G` of nilpotency class at most `r`: an ordered basis
`gen : Fin dim → G` with nondecreasing weights `1 ≤ wt i ≤ r` summing to the Bass–Guivarc'h degree,
bijective ordered-product coordinates `evalProd`, and graded commutator support. -/
structure MalcevBasis (G : Type*) [Group G] (r : ℕ) where
  /-- Number of basis elements (Hirsch length of `G`). -/
  dim : ℕ
  /-- Ordered Malcev generating basis `g_0, ..., g_{dim-1}`. -/
  gen : Fin dim → G
  /-- Nondecreasing filtration weights `1 ≤ wt i ≤ r` associated with each basis element. -/
  wt : Fin dim → ℕ
  wt_pos : ∀ i, 1 ≤ wt i
  wt_le : ∀ i, wt i ≤ r
  wt_mono : Monotone wt
  sum_wt : ∑ i : Fin dim, wt i = Group.bassGuivarchStepSum G r
  /-- Coordinate bijection sending integer tuples to ordered products `∏ i, gen i ^ e i`. -/
  evalProd : (Fin dim → ℤ) ≃ G
  evalProd_eq : ∀ e, evalProd e = evalOrdered gen e
  comm_support : ∀ i j l : Fin dim, evalProd.symm ⁅gen i, gen j⁆ l ≠ 0 → wt i + wt j ≤ wt l
  tail_mul_closed : ∀ (k : ℕ) (e₁ e₂ : Fin dim → ℤ),
    (∀ i : Fin dim, i.val < k → e₁ i = 0) →
    (∀ i : Fin dim, i.val < k → e₂ i = 0) →
    ∀ i : Fin dim, i.val < k → evalProd.symm (evalProd e₁ * evalProd e₂) i = 0
  tail_inv_closed : ∀ (k : ℕ) (e : Fin dim → ℤ),
    (∀ i : Fin dim, i.val < k → e i = 0) →
    ∀ i : Fin dim, i.val < k → evalProd.symm (evalProd e)⁻¹ i = 0
  gen_mem_isolator : ∀ i : Fin dim, gen i ∈ (Group.lowerCentralSeriesOne G (wt i)).isolator
  coord_zero_of_mem_isolator : ∀ (w : ℕ) (x : G),
    x ∈ (Group.lowerCentralSeriesOne G w).isolator →
    ∀ i : Fin dim, wt i < w → evalProd.symm x i = 0

/-- Helper: concatenate `r` layers of sizes `rk (k' + 1)` into a single `Fin dim` basis. -/
private lemma exists_malcevSystem_aux {G : Type*} [Group G] [Group.FG G]
    {r : ℕ} (hr : (⊤ : Subgroup G).lowerCentralSeries r = ⊥)
    (htf : IsMulTorsionFree G) :
    Nonempty (MalcevBasis G r) := by
  classical
  have hnil : Group.IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨r, hr⟩
  have hiso_top : isoFilt G 1 = ⊤ := top_unique <| by
    rw [← Group.lowerCentralSeriesOne_one G]
    exact (Group.lowerCentralSeriesOne G 1).le_isolator
  have hiso_bot : isoFilt G (r + 1) = ⊥ := by
    have hlcs : Group.lowerCentralSeriesOne G (r + 1) = ⊥ := by
      rw [Group.lowerCentralSeriesOne_succ]; exact hr
    have hpt : isoFilt G (r + 1) = Group.periodicTorsion G := by
      dsimp only [isoFilt]; rw [hlcs, Group.periodicTorsion_eq_bot_isolator G]
    rw [hpt, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨m, hm, hxm⟩ := isOfFinOrder_iff_pow_eq_one.mp (Group.mem_periodicTorsion_iff.mp hx)
    exact Group.isMulTorsionFree_iff_pow_eq_one.mp htf m hm x hxm
  let rk : ℕ → ℕ := Group.lowerCentralFactorRank G
  have hlayer (k' : Fin r) :
      ∃ (g : Fin (rk (k'.val + 1)) → G)
        (φ : ↥(isoFilt G (k'.val + 1)) →* (Fin (rk (k'.val + 1)) → Multiplicative ℤ))
        (hg : ∀ j, g j ∈ isoFilt G (k'.val + 1)),
        (∀ x : ↥(isoFilt G (k'.val + 1)), φ x = 1 ↔ x.val ∈ isoFilt G (k'.val + 2)) ∧
        (∀ j, φ ⟨g j, hg j⟩ = Pi.mulSingle j (Multiplicative.ofAdd 1)) := by
    have : ((isoFilt G (k'.val + 2)).subgroupOf (isoFilt G (k'.val + 1))).Normal :=
      (Subgroup.instNormalIsolatorOfIsLocallyNilpotent
        (Group.lowerCentralSeriesOne G (k'.val + 2))).subgroupOf _
    obtain ⟨eI⟩ := exists_isoFilt_quotient_equiv (G := G) (Nat.succ_pos k'.val)
    let lift_b (j : Fin (rk (k'.val + 1))) : ↥(isoFilt G (k'.val + 1)) :=
      (QuotientGroup.mk_surjective (eI.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)))).choose
    have hlift_spec (j : Fin (rk (k'.val + 1))) : QuotientGroup.mk (lift_b j) =
        eI.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)) :=
      (QuotientGroup.mk_surjective _).choose_spec
    let φ : ↥(isoFilt G (k'.val + 1)) →* (Fin (rk (k'.val + 1)) → Multiplicative ℤ) :=
      eI.toMonoidHom.comp (QuotientGroup.mk' _)
    refine ⟨fun j ↦ (lift_b j).val, φ, fun j ↦ (lift_b j).property, fun x ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [φ]
      rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        map_eq_one_iff eI eI.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
        Subgroup.mem_subgroupOf]
    · dsimp only [φ]
      rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        QuotientGroup.mk'_apply, show (⟨(lift_b j).val, (lift_b j).property⟩ :
          ↥(isoFilt G (k'.val + 1))) = lift_b j from rfl, hlift_spec, MulEquiv.apply_symm_apply]
  choose g φ hg_mem hφ_ker hφ_gen using hlayer
  let B : List (G × ℕ) := (List.finRange r).flatMap fun k' ↦
    (List.finRange (rk (k'.val + 1))).map fun j ↦ (g k' j, k'.val + 1)
  set dim : ℕ := B.length
  let gen (i : Fin dim) : G := (B.get i).1
  let wt (i : Fin dim) : ℕ := (B.get i).2
  have hwt_props (i : Fin dim) : 1 ≤ wt i ∧ wt i ≤ r ∧ gen i ∈ isoFilt G (wt i) := by
    obtain ⟨k', -, hmem⟩ := List.mem_flatMap.mp (List.get_mem B i)
    obtain ⟨j, -, heq⟩ := List.mem_map.mp hmem
    change 1 ≤ (B.get i).2 ∧ (B.get i).2 ≤ r ∧ (B.get i).1 ∈ isoFilt G (B.get i).2
    rw [← heq]
    exact ⟨Nat.succ_pos _, k'.isLt, hg_mem k' j⟩
  -- Index map between `Σ k' : Fin r, Fin (rk (k'.val + 1))` and `Fin dim`, preserving order.
  let layerList (k' : Fin r) : List (G × ℕ) :=
    (List.finRange (rk (k'.val + 1))).map fun j ↦ (g k' j, k'.val + 1)
  have hB_eq : B = (List.finRange r).flatMap layerList := rfl
  let offset (m : ℕ) : ℕ := ∑ k' ∈ Finset.univ.filter (fun k' : Fin r ↦ k'.val < m),
    rk (k'.val + 1)
  have hlen_prefix (m : ℕ) (hm : m ≤ r) :
      (((List.finRange r).take m).flatMap layerList).length = offset m := by
    induction m with
    | zero => simp [offset]
    | succ m ih =>
      have htake : (List.finRange r).take (m + 1) =
          (List.finRange r).take m ++ [⟨m, hm⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.flatMap_append, List.length_append, ih (Nat.le_of_succ_le hm)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, layerList, List.length_map,
        List.length_finRange]
      have hfilt : Finset.univ.filter (fun k' : Fin r ↦ k'.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun k' : Fin r ↦ k'.val < m)) := by
        ext k'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨m, hm⟩ : Fin r) ∉ Finset.univ.filter (fun k' : Fin r ↦ k'.val < m) := by
        simp
      dsimp only [offset]
      rw [hfilt, Finset.sum_insert hnot, add_comm]
  have hdim_eq : dim = offset r := by
    have htake : (List.finRange r).take r = List.finRange r := by simp
    simpa [dim, hB_eq, htake] using hlen_prefix r le_rfl
  -- Layer-block indexing: for `k' : Fin r` and `j : Fin (rk (k'.val + 1))`, its index in `Fin dim`.
  have hlt_dim (k' : Fin r) (j : Fin (rk (k'.val + 1))) : offset k'.val + j.val < dim := by
    have h1 : offset (k'.val + 1) ≤ offset r := by
      dsimp only [offset]
      refine Finset.sum_le_sum_of_subset (fun x hx ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    have h2 : offset (k'.val + 1) = offset k'.val + rk (k'.val + 1) := by
      have hfilt : Finset.univ.filter (fun x : Fin r ↦ x.val < k'.val + 1) =
          insert k' (Finset.univ.filter (fun x : Fin r ↦ x.val < k'.val)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : k' ∉ Finset.univ.filter (fun x : Fin r ↦ x.val < k'.val) := by simp
      dsimp only [offset]
      rw [hfilt, Finset.sum_insert hnot, add_comm]
    omega
  let idx (k' : Fin r) (j : Fin (rk (k'.val + 1))) : Fin dim :=
    ⟨offset k'.val + j.val, hlt_dim k' j⟩
  have hB_get_idx (k' : Fin r) (j : Fin (rk (k'.val + 1))) :
      B.get (idx k' j) = (g k' j, k'.val + 1) := by
    have hsplit : List.finRange r =
        (List.finRange r).take k'.val ++ k' :: (List.finRange r).drop (k'.val + 1) := by
      have h1 := (List.take_append_drop k'.val (List.finRange r)).symm
      rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange] at h1
      simpa using h1
    have hBsplit : B = ((List.finRange r).take k'.val).flatMap layerList ++
        (layerList k' ++ ((List.finRange r).drop (k'.val + 1)).flatMap layerList) := by
      conv_lhs => rw [hB_eq, hsplit]
      rw [List.flatMap_append, List.flatMap_cons]
    have hlen_l : (((List.finRange r).take k'.val).flatMap layerList).length = offset k'.val :=
      hlen_prefix k'.val k'.isLt.le
    have hget : B[offset k'.val + j.val]'(hlt_dim k' j) = (g k' j, k'.val + 1) := by
      conv_lhs => simp only [hBsplit]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_l, Nat.add_sub_cancel_left]
      rw [List.getElem_append_left (by simp [layerList])]
      simp [layerList]
    exact hget
  have hwt_mono : Monotone wt := by
    -- Every index `i : Fin dim` corresponds to a unique `(k', j)`.
    have hex_layer : ∀ i : Fin dim, ∃ (k' : Fin r) (j : Fin (rk (k'.val + 1))), idx k' j = i := by
      intro i
      have hex_m : ∃ m : ℕ, m < r ∧ offset m ≤ i.val ∧ i.val < offset (m + 1) := by
        have hi_lt : i.val < offset r := hdim_eq ▸ i.isLt
        have hstep : ∀ n ≤ r, i.val < offset n →
            ∃ m < n, offset m ≤ i.val ∧ i.val < offset (m + 1) := by
          intro n
          induction n with
          | zero => intro _ h; simp [offset] at h
          | succ n ih =>
            intro hn hlt
            by_cases hprev : i.val < offset n
            · obtain ⟨m, hm, h1, h2⟩ := ih (Nat.le_of_succ_le hn) hprev
              exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
            · exact ⟨n, Nat.lt_succ_self n, not_lt.mp hprev, hlt⟩
        exact hstep r le_rfl hi_lt
      obtain ⟨m, hmr, h1, h2⟩ := hex_m
      let k' : Fin r := ⟨m, hmr⟩
      have hoff_succ : offset (m + 1) = offset m + rk (m + 1) := by
        have hfilt : Finset.univ.filter (fun x : Fin r ↦ x.val < m + 1) =
            insert k' (Finset.univ.filter (fun x : Fin r ↦ x.val < m)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          dsimp only [k']; omega
        have hnot : k' ∉ Finset.univ.filter (fun x : Fin r ↦ x.val < m) := by simp [k']
        dsimp only [offset]
        rw [hfilt, Finset.sum_insert hnot, add_comm]
      refine ⟨k', ⟨i.val - offset m, by dsimp only [k']; omega⟩, Fin.ext ?_⟩
      dsimp only [idx, k']; omega
    intro i₁ i₂ hle
    obtain ⟨k₁, j₁, rfl⟩ := hex_layer i₁
    obtain ⟨k₂, j₂, rfl⟩ := hex_layer i₂
    have hwt1 : wt (idx k₁ j₁) = k₁.val + 1 := congrArg Prod.snd (hB_get_idx k₁ j₁)
    have hwt2 : wt (idx k₂ j₂) = k₂.val + 1 := congrArg Prod.snd (hB_get_idx k₂ j₂)
    rw [hwt1, hwt2]
    by_contra hgt
    push Not at hgt
    have hk : k₂.val + 1 ≤ k₁.val := by omega
    have hoff_le : offset (k₂.val + 1) ≤ offset k₁.val := by
      dsimp only [offset]
      refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    have hoff_succ : offset (k₂.val + 1) = offset k₂.val + rk (k₂.val + 1) := by
      have hfilt : Finset.univ.filter (fun x : Fin r ↦ x.val < k₂.val + 1) =
          insert k₂ (Finset.univ.filter (fun x : Fin r ↦ x.val < k₂.val)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : k₂ ∉ Finset.univ.filter (fun x : Fin r ↦ x.val < k₂.val) := by simp
      dsimp only [offset]
      rw [hfilt, Finset.sum_insert hnot, add_comm]
    have hle' : offset k₁.val + j₁.val ≤ offset k₂.val + j₂.val := hle
    have := j₂.isLt
    omega
  have hsum_wt : ∑ i : Fin dim, wt i = Group.bassGuivarchStepSum G r := by
    have hlist_sum : (B.map Prod.snd).sum = ∑ i : Fin dim, wt i := by
      rw [← Fin.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [dim]) fun i hi _ ↦ ?_
      simp [wt]
    have hsum_fm : ∀ (L : List (Fin r)),
        (L.flatMap (fun k' ↦ (layerList k').map Prod.snd)).sum =
          (L.map fun k' ↦ ((layerList k').map Prod.snd).sum).sum := by
      intro L; induction L with
      | nil => rfl
      | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
    rw [← hlist_sum, hB_eq, List.map_flatMap, hsum_fm]
    have hmap : ((List.finRange r).map fun k' ↦ ((layerList k').map Prod.snd).sum) =
        (List.finRange r).map fun k' ↦ (k'.val + 1) * rk (k'.val + 1) := by
      refine List.map_congr_left fun k' _ ↦ ?_
      simp [layerList, List.map_map, Function.comp_def, mul_comm]
    rw [hmap, show ((List.finRange r).map fun k' ↦ (k'.val + 1) * rk (k'.val + 1)).sum =
        ∑ k' : Fin r, (k'.val + 1) * rk (k'.val + 1) by
      rw [← Fin.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp]
    rw [Group.bassGuivarchStepSum_def]
    dsimp only [rk]
    refine Finset.sum_bij (fun k' _ ↦ k'.val + 1)
      (fun k' _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k'.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by dsimp only; have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  -- Helper: evaluate a single layer block `k'` of exponents `e : Fin dim → ℤ`.
  let blockProd (k' : Fin r) (e : Fin dim → ℤ) : G :=
    ((List.finRange (rk (k'.val + 1))).map fun j ↦ g k' j ^ e (idx k' j)).prod
  have hblock_mem (k' : Fin r) (e : Fin dim → ℤ) : blockProd k' e ∈ isoFilt G (k'.val + 1) := by
    dsimp only [blockProd]
    refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact zpow_mem (hg_mem k' j) _
  have hφ_block (k' : Fin r) (e : Fin dim → ℤ) :
      φ k' ⟨blockProd k' e, hblock_mem k' e⟩ =
        fun j ↦ Multiplicative.ofAdd (e (idx k' j)) := by
    let p_sub : ↥(isoFilt G (k'.val + 1)) :=
      ((List.finRange (rk (k'.val + 1))).map fun j ↦
        (⟨g k' j, hg_mem k' j⟩ : ↥(isoFilt G (k'.val + 1))) ^ e (idx k' j)).prod
    have hp_val : p_sub.val = blockProd k' e := by
      change (isoFilt G (k'.val + 1)).subtype p_sub = _
      dsimp only [p_sub, blockProd]
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun j _ ↦ by simp)
    have hsub_eq : (⟨blockProd k' e, hblock_mem k' e⟩ : ↥(isoFilt G (k'.val + 1))) = p_sub :=
      Subtype.ext hp_val.symm
    rw [hsub_eq]
    dsimp only [p_sub]
    rw [map_list_prod, List.map_map, list_prod_finRange]
    funext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · simp only [Function.comp_apply]
      rw [map_zpow, hφ_gen k' j]
      change (Pi.mulSingle (M := fun _ ↦ Multiplicative ℤ) j (Multiplicative.ofAdd (1 : ℤ)) j)
        ^ e (idx k' j) = _
      rw [Pi.mulSingle_eq_same, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
    · intro i _ hij
      simp only [Function.comp_apply]
      rw [map_zpow, hφ_gen k' i]
      change (Pi.mulSingle (M := fun _ ↦ Multiplicative ℤ) i (Multiplicative.ofAdd (1 : ℤ)) j)
        ^ e (idx k' i) = 1
      rw [Pi.mulSingle_eq_of_ne hij.symm, one_zpow]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  -- Decompose `evalOrdered gen e` as the product of the `r` layer blocks.
  have heval_blocks (e : Fin dim → ℤ) :
      evalOrdered gen e = ((List.finRange r).map fun k' ↦ blockProd k' e).prod := by
    -- Show suffix of `finRange dim` matches suffix of `finRange r`.
    have hdrop : ∀ m ≤ r,
        (((List.finRange dim).drop (offset m)).map fun i ↦ gen i ^ e i).prod =
          (((List.finRange r).drop m).map fun k' ↦ blockProd k' e).prod := by
      intro m
      induction hrem : r - m generalizing m with
      | zero =>
        intro hm
        have hmr : m = r := by omega
        subst hmr
        rw [List.drop_eq_nil_of_le (by simp [hdim_eq]), List.drop_eq_nil_of_le (by simp)]
        simp
      | succ rem ih =>
        intro hm
        have hmr : m < r := by omega
        let k' : Fin r := ⟨m, hmr⟩
        have hoff_succ : offset (m + 1) = offset m + rk (m + 1) := by
          have hfilt : Finset.univ.filter (fun x : Fin r ↦ x.val < m + 1) =
              insert k' (Finset.univ.filter (fun x : Fin r ↦ x.val < m)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            dsimp only [k']; omega
          have hnot : k' ∉ Finset.univ.filter (fun x : Fin r ↦ x.val < m) := by simp [k']
          dsimp only [offset]
          rw [hfilt, Finset.sum_insert hnot, add_comm]
        have hdrop_r : (List.finRange r).drop m = k' :: (List.finRange r).drop (m + 1) := by
          rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact hmr),
            List.getElem_finRange]
          rfl
        have hdrop_dim : (List.finRange dim).drop (offset m) =
            ((List.finRange (rk (m + 1))).map (idx k')) ++
              (List.finRange dim).drop (offset (m + 1)) := by
          have h1 := (List.take_append_drop (rk (m + 1)) ((List.finRange dim).drop (offset m))).symm
          rw [List.drop_drop, ← hoff_succ] at h1
          rw [h1]
          congr 1
          have hle_dim : offset m + rk (m + 1) ≤ dim := by
            rw [← hoff_succ, hdim_eq]
            dsimp only [offset]
            refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            omega
          refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
          simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange, List.getElem_map]
          exact Fin.ext rfl
        rw [hdrop_r, hdrop_dim, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
          ih (m + 1) (by omega) (by omega)]
        congr 1
        rw [List.map_map]
        refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
        have hgen : gen (idx k' j) = g k' j := congrArg Prod.fst (hB_get_idx k' j)
        simp [hgen]
    simpa [evalOrdered, offset] using hdrop 0 (Nat.zero_le r)
  -- Helper: any element `x ∈ isoFilt G (m + 1)` is a product of layers `≥ m`.
  have hlayer_surj : ∀ m ≤ r, ∀ x ∈ isoFilt G (m + 1),
      ∃ e : Fin dim → ℤ, (∀ i : Fin dim, i.val < offset m → e i = 0) ∧ evalOrdered gen e = x := by
    intro m
    induction hrem : r - m generalizing m with
    | zero =>
      intro hm x hx
      have hmr : m = r := by omega
      subst hmr
      rw [hiso_bot, Subgroup.mem_bot] at hx
      subst hx
      exact ⟨0, fun _ _ ↦ rfl, evalOrdered_zero gen⟩
    | succ rem ih =>
      intro hm x hx
      have hmr : m < r := by omega
      let k' : Fin r := ⟨m, hmr⟩
      let c (j : Fin (rk (m + 1))) : ℤ := (φ k' ⟨x, hx⟩ j).toAdd
      let p : G := ((List.finRange (rk (m + 1))).map fun j ↦ g k' j ^ c j).prod
      have hp_mem : p ∈ isoFilt G (m + 1) := by
        refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
        exact zpow_mem (hg_mem k' j) _
      have hp_φ : φ k' ⟨p, hp_mem⟩ = φ k' ⟨x, hx⟩ := by
        let e_tmp (i : Fin dim) : ℤ :=
          if h : offset m ≤ i.val ∧ i.val < offset m + rk (m + 1) then
            c ⟨i.val - offset m, by omega⟩
          else 0
        have he_idx (j : Fin (rk (m + 1))) : e_tmp (idx k' j) = c j := by
          dsimp only [e_tmp, idx, k']
          have hcond : offset m ≤ offset m + j.val ∧ offset m + j.val < offset m + rk (m + 1) :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
          simp [hcond]
        have hbp : blockProd k' e_tmp = p := by
          dsimp only [blockProd, p]
          exact congrArg List.prod (List.map_congr_left fun j _ ↦ by rw [he_idx])
        have hEq : (⟨p, hp_mem⟩ : ↥(isoFilt G (m + 1))) =
            ⟨blockProd k' e_tmp, hblock_mem k' e_tmp⟩ :=
          Subtype.ext hbp.symm
        rw [hEq, hφ_block]
        ext j
        simp [he_idx, c]
      have hrem_mem : p⁻¹ * x ∈ isoFilt G (m + 2) := by
        have h1 : φ k' (⟨p, hp_mem⟩⁻¹ * ⟨x, hx⟩) = 1 := by
          rw [map_mul, map_inv, hp_φ, inv_mul_cancel]
        exact (hφ_ker k' _).mp h1
      obtain ⟨e', he'_zero, he'_eval⟩ := ih (m + 1) (by omega) (by omega) (p⁻¹ * x) hrem_mem
      have hoff_succ : offset (m + 1) = offset m + rk (m + 1) := by
        have hfilt : Finset.univ.filter (fun u : Fin r ↦ u.val < m + 1) =
            insert k' (Finset.univ.filter (fun u : Fin r ↦ u.val < m)) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          dsimp only [k']; omega
        have hnot : k' ∉ Finset.univ.filter (fun u : Fin r ↦ u.val < m) := by simp [k']
        dsimp only [offset]
        rw [hfilt, Finset.sum_insert hnot, add_comm]
      let e (i : Fin dim) : ℤ :=
        if h : offset m ≤ i.val ∧ i.val < offset (m + 1) then
          c ⟨i.val - offset m, by omega⟩
        else e' i
      refine ⟨e, fun i hi ↦ ?_, ?_⟩
      · have hnot : ¬ (offset m ≤ i.val ∧ i.val < offset (m + 1)) := by omega
        dsimp only [e]; simp only [hnot, ↓reduceDIte]
        exact he'_zero i (by omega)
      · rw [heval_blocks]
        have hblocks_eq : ∀ u : Fin r,
            blockProd u e = if u.val < m then 1 else if u = k' then p else blockProd u e' := by
          intro u
          by_cases hu_lt : u.val < m
          · simp only [hu_lt, ↓reduceIte]
            dsimp only [blockProd]
            have hall : ∀ j : Fin (rk (u.val + 1)), e (idx u j) = 0 := fun j ↦ by
              have hlt_off : (idx u j).val < offset m := by
                have h1 : offset (u.val + 1) ≤ offset m := by
                  dsimp only [offset]
                  refine Finset.sum_le_sum_of_subset fun v hv ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                  omega
                have h2 : offset (u.val + 1) = offset u.val + rk (u.val + 1) := by
                  have hfilt : Finset.univ.filter (fun v : Fin r ↦ v.val < u.val + 1) =
                      insert u (Finset.univ.filter (fun v : Fin r ↦ v.val < u.val)) := by
                    ext v
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                      Fin.ext_iff]
                    omega
                  have hnot : u ∉ Finset.univ.filter (fun v : Fin r ↦ v.val < u.val) := by simp
                  dsimp only [offset]
                  rw [hfilt, Finset.sum_insert hnot, add_comm]
                dsimp only [idx]; omega
              have hnot : ¬ (offset m ≤ (idx u j).val ∧
                  (idx u j).val < offset (m + 1)) := by omega
              dsimp only [e]; simp only [hnot, ↓reduceDIte]
              exact he'_zero _ (by omega)
            have hmap1 : ((List.finRange (rk (u.val + 1))).map fun j ↦ g u j ^ e (idx u j)) =
                List.replicate (rk (u.val + 1)) 1 := by
              refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
              simp [hall]
            rw [hmap1, List.prod_replicate, one_pow]
          · simp only [hu_lt, ↓reduceIte]
            by_cases huk : u = k'
            · subst huk; simp only [↓reduceIte]; dsimp only [blockProd, p]
              refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
              dsimp only [e, idx, k']
              have hcond : offset m ≤ offset m + j.val ∧ offset m + j.val < offset (m + 1) := by
                have := j.isLt; dsimp only [k'] at this; omega
              congr 1; simp [hcond]
            · simp only [huk, ↓reduceIte]; dsimp only [blockProd]
              refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
              have hu_gt : m + 1 ≤ u.val := by
                have hne : u.val ≠ m := fun h ↦ huk (Fin.ext h)
                omega
              have hge : offset (m + 1) ≤ (idx u j).val := by
                have h1 : offset (m + 1) ≤ offset u.val := by
                  dsimp only [offset]
                  refine Finset.sum_le_sum_of_subset fun v hv ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                  omega
                dsimp only [idx]; omega
              have hnot : ¬ (offset m ≤ (idx u j).val ∧
                  (idx u j).val < offset (m + 1)) := by omega
              dsimp only [e]; simp only [hnot, ↓reduceDIte]
        -- Split `List.finRange r` at `m`.
        have hsplit : List.finRange r =
            (List.finRange r).take m ++ k' :: (List.finRange r).drop (m + 1) := by
          have h1 := (List.take_append_drop m (List.finRange r)).symm
          rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact hmr),
            List.getElem_finRange] at h1
          exact h1
        have hpref1 : (((List.finRange r).take m).map fun u ↦ blockProd u e).prod = 1 := by
          have hmap : (((List.finRange r).take m).map fun u ↦ blockProd u e) =
              List.replicate m 1 := by
            refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
            simp only [List.getElem_map, List.getElem_take, List.getElem_finRange,
              List.getElem_replicate]
            rw [hblocks_eq]; simp [show j < m by simp at hj; omega]
          rw [hmap, List.prod_replicate, one_pow]
        have hpref1' :
            (((List.finRange r).take (m + 1)).map fun u ↦ blockProd u e').prod = 1 := by
          refine List.prod_eq_one fun y hy ↦ ?_
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
          obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu
          simp only [List.length_take, List.length_finRange, lt_min_iff] at hj
          have hu'_val : u.val = j := by rw [← hju]; simp
          dsimp only [blockProd]
          refine List.prod_eq_one fun z hz ↦ ?_
          obtain ⟨l, -, rfl⟩ := List.mem_map.mp hz
          let u' : Fin r := u
          have hlt_off : (idx u' l).val < offset (m + 1) := by
            have h1 : offset (u'.val + 1) ≤ offset (m + 1) := by
              dsimp only [offset]
              refine Finset.sum_le_sum_of_subset fun v hv ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              omega
            have h2 : offset (u'.val + 1) = offset u'.val + rk (u'.val + 1) := by
              have hfilt : Finset.univ.filter (fun v : Fin r ↦ v.val < u'.val + 1) =
                  insert u' (Finset.univ.filter (fun v : Fin r ↦ v.val < u'.val)) := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]
                omega
              have hnot : u' ∉ Finset.univ.filter (fun v : Fin r ↦ v.val < u'.val) := by simp
              dsimp only [offset]
              rw [hfilt, Finset.sum_insert hnot, add_comm]
            have := l.isLt
            dsimp only [u', idx] at *; omega
          rw [he'_zero _ hlt_off, zpow_zero]
        have hsuff_eq : (((List.finRange r).drop (m + 1)).map fun u ↦ blockProd u e) =
            (((List.finRange r).drop (m + 1)).map fun u ↦ blockProd u e') := by
          refine List.map_congr_left fun u hu ↦ ?_
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
          simp only [List.length_drop, List.length_finRange] at hj
          simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
          rw [hblocks_eq]
          have h1 : ¬ (m + 1 + j < m) := by omega
          have h2 : (⟨m + 1 + j, by omega⟩ : Fin r) ≠ k' := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [k'] at this; omega
          simp [h1, h2]
        have he'_split : p⁻¹ * x =
            (((List.finRange r).drop (m + 1)).map fun u ↦ blockProd u e').prod := by
          rw [← he'_eval, heval_blocks]
          conv_lhs => rw [← List.take_append_drop (m + 1) (List.finRange r)]
          rw [List.map_append, List.prod_append, hpref1', one_mul]
        conv_lhs => rw [hsplit]
        rw [List.map_append, List.prod_append, hpref1, one_mul, List.map_cons, List.prod_cons,
          hblocks_eq k', show (if k'.val < m then (1 : G) else if k' = k' then p else
            blockProd k' e') = p by simp [k'],
          hsuff_eq, ← he'_split,
          mul_inv_cancel_left]
  -- Injectivity of `evalOrdered gen`: layer by layer via `φ`.
  have heval_inj : Function.Injective (evalOrdered gen) := by
    intro e₁ e₂ hEq
    have hlayer_eq : ∀ m ≤ r, ∀ i : Fin dim, i.val < offset m → e₁ i = e₂ i := by
      intro m
      induction m with
      | zero => intro _ i hi; simp [offset] at hi
      | succ m ih =>
        intro hm
        have hprev := ih (Nat.le_of_succ_le hm)
        let k' : Fin r := ⟨m, hm⟩
        have hoff_succ : offset (m + 1) = offset m + rk (m + 1) := by
          have hfilt : Finset.univ.filter (fun u : Fin r ↦ u.val < m + 1) =
              insert k' (Finset.univ.filter (fun u : Fin r ↦ u.val < m)) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            dsimp only [k']; omega
          have hnot : k' ∉ Finset.univ.filter (fun u : Fin r ↦ u.val < m) := by simp [k']
          dsimp only [offset]
          rw [hfilt, Finset.sum_insert hnot, add_comm]
        -- Cancel the identical prefix of layers `< m`.
        have hsplit : List.finRange r =
            (List.finRange r).take m ++ k' :: (List.finRange r).drop (m + 1) := by
          have h1 := (List.take_append_drop m (List.finRange r)).symm
          rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact hm),
            List.getElem_finRange] at h1
          exact h1
        have hpref_eq : (((List.finRange r).take m).map fun u ↦ blockProd u e₁) =
            (((List.finRange r).take m).map fun u ↦ blockProd u e₂) := by
          refine List.map_congr_left fun u hu ↦ ?_
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
          simp only [List.length_take, List.length_finRange, lt_min_iff] at hj
          simp only [List.getElem_take, List.getElem_finRange, Fin.cast_mk]
          dsimp only [blockProd]
          refine congrArg List.prod (List.map_congr_left fun l _ ↦ ?_)
          have hj_lt : j < m := hj.1
          have hlt_off : (idx ⟨j, by omega⟩ l).val < offset m := by
            have h1 : offset (j + 1) ≤ offset m := by
              dsimp only [offset]
              refine Finset.sum_le_sum_of_subset fun v hv ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              omega
            have h2 : offset (j + 1) = offset j + rk (j + 1) := by
              let uj : Fin r := ⟨j, by omega⟩
              have hfilt : Finset.univ.filter (fun v : Fin r ↦ v.val < j + 1) =
                  insert uj (Finset.univ.filter (fun v : Fin r ↦ v.val < j)) := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]
                dsimp only [uj]; omega
              have hnot : uj ∉ Finset.univ.filter (fun v : Fin r ↦ v.val < j) := by simp [uj]
              dsimp only [offset]
              rw [hfilt, Finset.sum_insert hnot, add_comm]
            dsimp only [idx]; omega
          rw [hprev _ hlt_off]
        rw [heval_blocks, heval_blocks] at hEq
        rw [hsplit, List.map_append, List.map_append,
          List.prod_append, List.prod_append, hpref_eq, mul_right_inj, List.map_cons,
          List.map_cons, List.prod_cons, List.prod_cons] at hEq
        set tail₁ := (((List.finRange r).drop (m + 1)).map fun u ↦ blockProd u e₁).prod
        set tail₂ := (((List.finRange r).drop (m + 1)).map fun u ↦ blockProd u e₂).prod
        have htail_mem (e : Fin dim → ℤ) :
            (((List.finRange r).drop (m + 1)).map fun u ↦ blockProd u e).prod ∈
              isoFilt G (m + 2) := by
          refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
          simp only [List.length_drop, List.length_finRange] at hj
          simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
          exact isoFilt_antitone (show m + 2 ≤ (m + 1 + j) + 1 by omega)
            (hblock_mem ⟨m + 1 + j, by omega⟩ e)
        have hdiff_mem : (blockProd k' e₂)⁻¹ * blockProd k' e₁ ∈ isoFilt G (m + 2) := by
          have h1 : (blockProd k' e₂)⁻¹ * blockProd k' e₁ = tail₂ * tail₁⁻¹ := by
            calc (blockProd k' e₂)⁻¹ * blockProd k' e₁
                = (blockProd k' e₂)⁻¹ * (blockProd k' e₁ * tail₁) * tail₁⁻¹ := by group
              _ = (blockProd k' e₂)⁻¹ * (blockProd k' e₂ * tail₂) * tail₁⁻¹ := by rw [hEq]
              _ = tail₂ * tail₁⁻¹ := by group
          rw [h1]
          exact mul_mem (htail_mem e₂) (inv_mem (htail_mem e₁))
        have hφ_eq : φ k' ⟨blockProd k' e₁, hblock_mem k' e₁⟩ =
            φ k' ⟨blockProd k' e₂, hblock_mem k' e₂⟩ := by
          have h1 : φ k' (⟨blockProd k' e₂, hblock_mem k' e₂⟩⁻¹ *
              ⟨blockProd k' e₁, hblock_mem k' e₁⟩) = 1 :=
            (hφ_ker k' _).mpr hdiff_mem
          rw [map_mul, map_inv, inv_mul_eq_one] at h1
          exact h1.symm
        rw [hφ_block, hφ_block] at hφ_eq
        intro i hi
        by_cases hlt : i.val < offset m
        · exact hprev i hlt
        · let j : Fin (rk (m + 1)) := ⟨i.val - offset m, by omega⟩
          have hij : idx k' j = i := Fin.ext (by dsimp only [idx, k', j]; omega)
          have hEqj := congrFun hφ_eq j
          have hEqj' : e₁ (idx k' j) = e₂ (idx k' j) :=
            Multiplicative.ofAdd.injective hEqj
          rwa [hij] at hEqj'
    funext i
    exact hlayer_eq r le_rfl i (hdim_eq ▸ i.isLt)
  have heval_surj : Function.Surjective (evalOrdered gen) := fun x ↦ by
    obtain ⟨e, -, he⟩ := hlayer_surj 0 (Nat.zero_le r) x (hiso_top.symm ▸ Subgroup.mem_top x)
    exact ⟨e, he⟩
  let evalProd : (Fin dim → ℤ) ≃ G := Equiv.ofBijective (evalOrdered gen) ⟨heval_inj, heval_surj⟩
  -- Helper: membership in `isoFilt G (m + 1)` implies vanishing of coordinates `< offset m`.
  have hzero_of_isoFilt (m : ℕ) (hm : m ≤ r) (x : G) (hx : x ∈ isoFilt G (m + 1)) :
      ∀ i : Fin dim, i.val < offset m → evalProd.symm x i = 0 := by
    obtain ⟨e, he0, heval⟩ := hlayer_surj m hm x hx
    have hsymm : evalProd.symm x = e := by
      apply evalProd.injective
      rw [Equiv.apply_symm_apply]
      exact heval.symm
    rw [hsymm]
    exact he0
  -- Helper: any element with coords `< k` zero lies in `isoFilt G (wt ⟨k, _⟩)` (and conversely
  -- tail subgroups are closed under `*` and `⁻¹`).
  have hwt_lt_iff (m : ℕ) (hm : m ≤ r) (i : Fin dim) :
      i.val < offset m ↔ wt i ≤ m := by
    constructor
    · intro hlt
      by_contra hgt
      push Not at hgt
      -- Find `k'` for `i`.
      obtain ⟨k', j, hij⟩ : ∃ (k' : Fin r) (j : Fin (rk (k'.val + 1))), idx k' j = i := by
        have hstep : ∀ n ≤ r, i.val < offset n →
            ∃ u < n, offset u ≤ i.val ∧ i.val < offset (u + 1) := by
          intro n
          induction n with
          | zero => intro _ h; simp [offset] at h
          | succ n ih =>
            intro hn hlt'
            by_cases hprev : i.val < offset n
            · obtain ⟨u, hu, h1, h2⟩ := ih (Nat.le_of_succ_le hn) hprev
              exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
            · exact ⟨n, Nat.lt_succ_self n, not_lt.mp hprev, hlt'⟩
        obtain ⟨u, hur, h1, h2⟩ := hstep r le_rfl (hdim_eq ▸ i.isLt)
        let k' : Fin r := ⟨u, hur⟩
        have hoff_succ : offset (u + 1) = offset u + rk (u + 1) := by
          have hfilt : Finset.univ.filter (fun v : Fin r ↦ v.val < u + 1) =
              insert k' (Finset.univ.filter (fun v : Fin r ↦ v.val < u)) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            dsimp only [k']; omega
          have hnot : k' ∉ Finset.univ.filter (fun v : Fin r ↦ v.val < u) := by simp [k']
          dsimp only [offset]
          rw [hfilt, Finset.sum_insert hnot, add_comm]
        exact ⟨k', ⟨i.val - offset u, by dsimp only [k']; omega⟩,
          Fin.ext (by dsimp only [idx, k']; omega)⟩
      have hwti : wt i = k'.val + 1 := by rw [← hij]; exact congrArg Prod.snd (hB_get_idx k' j)
      have hmk : m ≤ k'.val := by omega
      have hoff_le : offset m ≤ offset k'.val := by
        dsimp only [offset]
        refine Finset.sum_le_sum_of_subset fun v hv ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        omega
      have hval : i.val = offset k'.val + j.val := by rw [← hij]
      omega
    · intro hle
      by_contra hge
      push Not at hge
      obtain ⟨k', j, hij⟩ : ∃ (k' : Fin r) (j : Fin (rk (k'.val + 1))), idx k' j = i := by
        have hstep : ∀ n ≤ r, i.val < offset n →
            ∃ u < n, offset u ≤ i.val ∧ i.val < offset (u + 1) := by
          intro n
          induction n with
          | zero => intro _ h; simp [offset] at h
          | succ n ih =>
            intro hn hlt'
            by_cases hprev : i.val < offset n
            · obtain ⟨u, hu, h1, h2⟩ := ih (Nat.le_of_succ_le hn) hprev
              exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
            · exact ⟨n, Nat.lt_succ_self n, not_lt.mp hprev, hlt'⟩
        obtain ⟨u, hur, h1, h2⟩ := hstep r le_rfl (hdim_eq ▸ i.isLt)
        let k' : Fin r := ⟨u, hur⟩
        have hoff_succ : offset (u + 1) = offset u + rk (u + 1) := by
          have hfilt : Finset.univ.filter (fun v : Fin r ↦ v.val < u + 1) =
              insert k' (Finset.univ.filter (fun v : Fin r ↦ v.val < u)) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            dsimp only [k']; omega
          have hnot : k' ∉ Finset.univ.filter (fun v : Fin r ↦ v.val < u) := by simp [k']
          dsimp only [offset]
          rw [hfilt, Finset.sum_insert hnot, add_comm]
        exact ⟨k', ⟨i.val - offset u, by dsimp only [k']; omega⟩,
          Fin.ext (by dsimp only [idx, k']; omega)⟩
      have hwti : wt i = k'.val + 1 := by rw [← hij]; exact congrArg Prod.snd (hB_get_idx k' j)
      have hkm : k'.val + 1 ≤ m := by omega
      have hoff_le : offset (k'.val + 1) ≤ offset m := by
        dsimp only [offset]
        refine Finset.sum_le_sum_of_subset fun v hv ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        omega
      have hoff_succ : offset (k'.val + 1) = offset k'.val + rk (k'.val + 1) := by
        have hfilt : Finset.univ.filter (fun v : Fin r ↦ v.val < k'.val + 1) =
            insert k' (Finset.univ.filter (fun v : Fin r ↦ v.val < k'.val)) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : k' ∉ Finset.univ.filter (fun v : Fin r ↦ v.val < k'.val) := by simp
        dsimp only [offset]
        rw [hfilt, Finset.sum_insert hnot, add_comm]
      have hval : i.val = offset k'.val + j.val := by rw [← hij]
      have := j.isLt
      omega
  -- Prove that each tail `T_k := {x | ∀ i < k, evalProd.symm x i = 0}` is a subgroup!
  have htail_sub (k : ℕ) :
      (∀ e₁ e₂ : Fin dim → ℤ, (∀ i : Fin dim, i.val < k → e₁ i = 0) →
        (∀ i : Fin dim, i.val < k → e₂ i = 0) →
        ∀ i : Fin dim, i.val < k → evalProd.symm (evalProd e₁ * evalProd e₂) i = 0) ∧
      (∀ e : Fin dim → ℤ, (∀ i : Fin dim, i.val < k → e i = 0) →
        ∀ i : Fin dim, i.val < k → evalProd.symm (evalProd e)⁻¹ i = 0) := by
    by_cases hk : k < dim
    · let i_k : Fin dim := ⟨k, hk⟩
      set w : ℕ := wt i_k
      have hw1 : 1 ≤ w := (hwt_props i_k).1
      have hwr : w ≤ r := (hwt_props i_k).2.1
      let k' : Fin r := ⟨w - 1, by omega⟩
      have hwk' : k'.val + 1 = w := by dsimp only [k']; omega
      -- Every `x` with `e i = 0` for `i < k` lies in `isoFilt G w`, and its `φ k'` image
      -- vanishes on all `j` with `idx k' j < k`.
      have hmem_iso (e : Fin dim → ℤ) (he : ∀ i : Fin dim, i.val < k → e i = 0) :
          evalProd e ∈ isoFilt G w := by
        change evalOrdered gen e ∈ isoFilt G w
        dsimp only [evalOrdered]
        refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
        by_cases hik : i.val < k
        · rw [he i hik, zpow_zero]; exact one_mem _
        · have hwi : w ≤ wt i := hwt_mono (show i_k ≤ i from Nat.le_of_not_lt hik)
          exact zpow_mem (isoFilt_antitone hwi (hwt_props i).2.2) _
      have hφ_eq (e : Fin dim → ℤ) (he : ∀ i : Fin dim, i.val < k → e i = 0) :
          φ k' ⟨evalProd e, hwk'.symm ▸ hmem_iso e he⟩ =
            fun j ↦ Multiplicative.ofAdd (e (idx k' j)) := by
        have hsplit : List.finRange r =
            (List.finRange r).take (w - 1) ++ k' :: (List.finRange r).drop w := by
          have h1 := (List.take_append_drop (w - 1) (List.finRange r)).symm
          rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_finRange] at h1
          simpa [k', show w - 1 + 1 = w by omega] using h1
        have hpref1 : (((List.finRange r).take (w - 1)).map fun u ↦ blockProd u e).prod = 1 := by
          refine List.prod_eq_one fun y hy ↦ ?_
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
          obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu
          simp only [List.length_take, List.length_finRange, lt_min_iff] at hj
          have hu'_val : u.val = j := by rw [← hju]; simp
          dsimp only [blockProd]
          refine List.prod_eq_one fun z hz ↦ ?_
          obtain ⟨l, -, rfl⟩ := List.mem_map.mp hz
          let u' : Fin r := u
          have hlt_k : (idx u' l).val < k := by
            have hwt_idx : wt (idx u' l) = u'.val + 1 := congrArg Prod.snd (hB_get_idx u' l)
            by_contra hge
            have := hwt_mono (show i_k ≤ idx u' l from Nat.le_of_not_lt hge)
            dsimp only [w] at hj; omega
          rw [he _ hlt_k, zpow_zero]
        have hsuff_mem : (((List.finRange r).drop w).map fun u ↦ blockProd u e).prod ∈
            isoFilt G (k'.val + 2) := by
          refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
          simp only [List.length_drop, List.length_finRange] at hj
          simp only [List.getElem_drop, List.getElem_finRange]
          exact isoFilt_antitone (by dsimp only [k']; omega) (hblock_mem ⟨w + j, by omega⟩ e)
        have hdecomp : evalProd e =
            blockProd k' e * (((List.finRange r).drop w).map fun u ↦ blockProd u e).prod := by
          change evalOrdered gen e = _
          conv_lhs => rw [heval_blocks, hsplit]
          rw [List.map_append, List.prod_append, hpref1, one_mul, List.map_cons, List.prod_cons]
        have hsub : (⟨evalProd e, hwk'.symm ▸ hmem_iso e he⟩ : ↥(isoFilt G (k'.val + 1))) =
            ⟨blockProd k' e, hblock_mem k' e⟩ *
              ⟨(((List.finRange r).drop w).map fun u ↦ blockProd u e).prod,
                isoFilt_antitone (by omega) hsuff_mem⟩ := Subtype.ext hdecomp
        have hker2 : φ k' ⟨(((List.finRange r).drop w).map fun u ↦ blockProd u e).prod,
            isoFilt_antitone (by omega) hsuff_mem⟩ = 1 := (hφ_ker k' _).mpr hsuff_mem
        rw [hsub, map_mul, hker2, mul_one, hφ_block]
      have hchar (x : G) (hx : x ∈ isoFilt G w)
          (hφx : ∀ j : Fin (rk (k'.val + 1)), (idx k' j).val < k →
            φ k' ⟨x, hwk'.symm ▸ hx⟩ j = 1) :
          ∀ i : Fin dim, i.val < k → evalProd.symm x i = 0 := by
        intro i hi
        have hzero_prev := hzero_of_isoFilt (w - 1) (by omega) x
          (by rwa [Nat.sub_add_cancel hw1])
        by_cases hlt_off : i.val < offset (w - 1)
        · exact hzero_prev i hlt_off
        · have hwi_ge : w ≤ wt i := by
            have := (hwt_lt_iff (w - 1) (by omega) i).not.mp hlt_off
            omega
          have hwi_le : wt i ≤ w := hwt_mono (show i ≤ i_k from hi.le)
          have hwi : wt i = w := le_antisymm hwi_le hwi_ge
          have hilt : i.val < offset w := (hwt_lt_iff w hwr i).mpr hwi_le
          have hoff_succ : offset w = offset (w - 1) + rk w := by
            have hfilt : Finset.univ.filter (fun u : Fin r ↦ u.val < w) =
                insert k' (Finset.univ.filter (fun u : Fin r ↦ u.val < w - 1)) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              dsimp only [k']; omega
            have hnot : k' ∉ Finset.univ.filter (fun u : Fin r ↦ u.val < w - 1) := by
              simp [k']
            dsimp only [offset]
            rw [hfilt, Finset.sum_insert hnot, hwk', add_comm]
          let j : Fin (rk (k'.val + 1)) := ⟨i.val - offset (w - 1), by rw [hwk']; omega⟩
          have hij : idx k' j = i := Fin.ext (by dsimp only [idx, k', j]; omega)
          have hφ_symm : φ k' ⟨x, hwk'.symm ▸ hx⟩ =
              fun l ↦ Multiplicative.ofAdd (evalProd.symm x (idx k' l)) := by
            -- Apply the same decomposition to `e := evalProd.symm x`.
            set e := evalProd.symm x
            have hsplit : List.finRange r =
                (List.finRange r).take (w - 1) ++ k' :: (List.finRange r).drop w := by
              have h1 := (List.take_append_drop (w - 1) (List.finRange r)).symm
              rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_finRange] at h1
              simpa [k', show w - 1 + 1 = w by omega] using h1
            have hpref1 : (((List.finRange r).take (w - 1)).map fun u ↦
                blockProd u e).prod = 1 := by
              refine List.prod_eq_one fun y hy ↦ ?_
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
              obtain ⟨a, ha, hau⟩ := List.mem_iff_getElem.mp hu
              simp only [List.length_take, List.length_finRange, lt_min_iff] at ha
              have hu'_val : u.val = a := by rw [← hau]; simp
              dsimp only [blockProd]
              refine List.prod_eq_one fun z hz ↦ ?_
              obtain ⟨l, -, rfl⟩ := List.mem_map.mp hz
              let u' : Fin r := u
              have hwt_l : wt (idx u' l) = u'.val + 1 := congrArg Prod.snd (hB_get_idx u' l)
              have hlt_off := (hwt_lt_iff (w - 1) (by omega) (idx u' l)).mpr (by omega)
              rw [hzero_prev _ hlt_off, zpow_zero]
            have hsuff_mem : (((List.finRange r).drop w).map fun u ↦ blockProd u e).prod ∈
                isoFilt G (k'.val + 2) := by
              refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
              obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hu
              simp only [List.length_drop, List.length_finRange] at ha
              simp only [List.getElem_drop, List.getElem_finRange]
              exact isoFilt_antitone (by dsimp only [k']; omega) (hblock_mem ⟨w + a, by omega⟩ e)
            have hdecomp : x =
                blockProd k' e * (((List.finRange r).drop w).map fun u ↦ blockProd u e).prod := by
              conv_lhs => rw [← evalProd.apply_symm_apply x]
              change evalOrdered gen e = _
              conv_lhs => rw [heval_blocks, hsplit]
              rw [List.map_append, List.prod_append, hpref1, one_mul, List.map_cons, List.prod_cons]
            have hsub : (⟨x, hwk'.symm ▸ hx⟩ : ↥(isoFilt G (k'.val + 1))) =
                ⟨blockProd k' e, hblock_mem k' e⟩ *
                  ⟨(((List.finRange r).drop w).map fun u ↦ blockProd u e).prod,
                    isoFilt_antitone (by omega) hsuff_mem⟩ := Subtype.ext hdecomp
            have hker2 : φ k' ⟨(((List.finRange r).drop w).map fun u ↦ blockProd u e).prod,
                isoFilt_antitone (by omega) hsuff_mem⟩ = 1 := (hφ_ker k' _).mpr hsuff_mem
            rw [hsub, map_mul, hker2, mul_one, hφ_block]
          have hj1 := hφx j (by rw [hij]; exact hi)
          rw [hφ_symm] at hj1
          have h0 : evalProd.symm x (idx k' j) = 0 := Multiplicative.ofAdd.injective hj1
          rwa [hij] at h0
      refine ⟨fun e₁ e₂ h₁ h₂ ↦ hchar _ (mul_mem (hmem_iso e₁ h₁) (hmem_iso e₂ h₂)) fun j hj ↦ ?_,
        fun e he ↦ hchar _ (inv_mem (hmem_iso e he)) fun j hj ↦ ?_⟩
      · have hprod : (⟨evalProd e₁ * evalProd e₂, hwk'.symm ▸ mul_mem (hmem_iso e₁ h₁)
            (hmem_iso e₂ h₂)⟩ : ↥(isoFilt G (k'.val + 1))) =
            ⟨evalProd e₁, hwk'.symm ▸ hmem_iso e₁ h₁⟩ *
              ⟨evalProd e₂, hwk'.symm ▸ hmem_iso e₂ h₂⟩ := rfl
        rw [hprod, map_mul, hφ_eq e₁ h₁, hφ_eq e₂ h₂]
        simp [h₁ _ hj, h₂ _ hj]
      · have hinv : (⟨(evalProd e)⁻¹, hwk'.symm ▸ inv_mem (hmem_iso e he)⟩ :
            ↥(isoFilt G (k'.val + 1))) = ⟨evalProd e, hwk'.symm ▸ hmem_iso e he⟩⁻¹ := rfl
        rw [hinv, map_inv, hφ_eq e he]
        simp [he _ hj]
    · -- `dim ≤ k`: every index `< dim` vanishes, so `evalProd e = 1`.
      have h1 (e : Fin dim → ℤ) (he : ∀ i : Fin dim, i.val < k → e i = 0) : evalProd e = 1 := by
        have h0 : e = 0 := funext fun i ↦ he i (lt_of_lt_of_le i.isLt (not_lt.mp hk))
        rw [h0]; exact evalOrdered_zero gen
      refine ⟨fun e₁ e₂ h₁ h₂ i _ ↦ ?_, fun e he i _ ↦ ?_⟩
      · rw [h1 e₁ h₁, h1 e₂ h₂, mul_one]
        have hsymm : evalProd.symm 1 = 0 := by
          apply evalProd.injective; rw [Equiv.apply_symm_apply]; exact (evalOrdered_zero gen).symm
        rw [hsymm]; rfl
      · rw [h1 e he, inv_one]
        have hsymm : evalProd.symm 1 = 0 := by
          apply evalProd.injective; rw [Equiv.apply_symm_apply]; exact (evalOrdered_zero gen).symm
        rw [hsymm]; rfl
  refine ⟨{
    dim := dim
    gen := gen
    wt := wt
    wt_pos := fun i ↦ (hwt_props i).1
    wt_le := fun i ↦ (hwt_props i).2.1
    wt_mono := hwt_mono
    sum_wt := hsum_wt
    evalProd := evalProd
    evalProd_eq := fun _ ↦ rfl
    comm_support := fun i j l hl ↦ by
      by_contra hlt
      push Not at hlt
      have hcomm : ⁅gen i, gen j⁆ ∈ isoFilt G (wt i + wt j) :=
        commutator_isoFilt_le (wt i) (wt j)
          (Subgroup.commutator_mem_commutator (hwt_props i).2.2 (hwt_props j).2.2)
      by_cases hsum_le : wt i + wt j ≤ r + 1
      · have h0 := hzero_of_isoFilt (wt i + wt j - 1) (by omega) ⁅gen i, gen j⁆
          (by simpa [Nat.sub_add_cancel (by have := (hwt_props i).1; omega : 1 ≤ wt i + wt j)]
            using hcomm) l ((hwt_lt_iff (wt i + wt j - 1) (by omega) l).mpr (by omega))
        exact hl h0
      · have hbot : ⁅gen i, gen j⁆ = 1 := by
          have := isoFilt_antitone (show r + 1 ≤ wt i + wt j by omega) hcomm
          rw [hiso_bot, Subgroup.mem_bot] at this
          exact this
        have hsymm : evalProd.symm 1 = 0 := by
          apply evalProd.injective; rw [Equiv.apply_symm_apply]; exact (evalOrdered_zero gen).symm
        rw [hbot, hsymm] at hl
        exact hl rfl
    tail_mul_closed := fun k ↦ (htail_sub k).1
    tail_inv_closed := fun k ↦ (htail_sub k).2
    gen_mem_isolator := fun i ↦ (hwt_props i).2.2
    coord_zero_of_mem_isolator := fun w x hx i hi ↦ by
      change x ∈ isoFilt G w at hx
      by_cases hw : w ≤ r + 1
      · have hw1 : 1 ≤ w := by have := (hwt_props i).1; omega
        exact hzero_of_isoFilt (w - 1) (by omega) x
          (by simpa [Nat.sub_add_cancel hw1] using hx) i
          ((hwt_lt_iff (w - 1) (by omega) i).mpr (by omega))
      · have hbot : x = 1 := by
          have := isoFilt_antitone (show r + 1 ≤ w by omega) hx
          rw [hiso_bot, Subgroup.mem_bot] at this
          exact this
        have hsymm : evalProd.symm 1 = 0 := by
          apply evalProd.injective
          rw [Equiv.apply_symm_apply]
          exact (evalOrdered_zero gen).symm
        rw [hbot, hsymm]; rfl
  }⟩

/-- Every finitely generated torsion-free nilpotent group of class at most `r` admits a
`MalcevBasis G r`. -/
theorem exists_malcevSystem {G : Type*} [Group G] [Group.FG G]
    {r : ℕ} (hr : (⊤ : Subgroup G).lowerCentralSeries r = ⊥)
    (htf : IsMulTorsionFree G) :
    Nonempty (MalcevBasis G r) :=
  exists_malcevSystem_aux hr htf

end MalcevBasisConstruction

end PaperLib.GroupTheory.Growth
