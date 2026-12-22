module

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import PaperLib.GroupTheory.FiniteAbelian.YehSubgroupCount
public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.GroupTheory.Torsion.Decomposition

/-!
# Subgroup Exponents, Minimal Generator Rank, and Torsion-Closure Bounds

Injective monotonicity of `yehRankCount`, elementary-divisor exponent bounds for subgroups of
finite abelian $p$-groups, minimal-generator-rank bounds for subgroup orders, and the
closure–torsion product divisibility and cardinality inequality for finite additive abelian groups
(proved under standard Lean axioms).

## Main declarations

* `AddCommGroup.yehRankCount_le_of_injective`, `AddCommGroup.yehRankCount_addSubgroup_le`:
  monotonicity of `yehRankCount` under injective homomorphisms and subgroup inclusions.
* `AddCommGroup.rank_eq_of_addEquiv_pi_zmod_prime_pow`,
  `AddCommGroup.rank_eq_card_of_addEquiv_pi_zmod_prime_pow`: minimal generator rank of a finite
  abelian $p$-group equals the number of nontrivial cyclic prime-power factors.
* `AddCommGroup.exists_antitone_addEquiv_pi_zmod_prime_pow_le`,
  `AddCommGroup.exists_addEquiv_pi_zmod_pow_le_of_le`,
  `AddCommGroup.natCard_addSubgroup_le_pow_sum_of_antitone_of_rank_le`,
  `AddCommGroup.natCard_closure_pi_zmod_prime_pow_le`: elementary-divisor exponent majorization and
  rank-bounded subgroup cardinality bounds in finite abelian $p$-groups.
* `AddCommGroup.rank_primaryComponent_closure_le`,
  `AddCommGroup.natCard_closure_mul_card_ker_nsmul_dvd`,
  `AddCommGroup.natCard_closure_mul_card_ker_nsmul_le`,
  `AddCommGroup.natCard_closure_le_mul_pow_div_card_ker_nsmul`: primary-part rank bound and the
  closure–torsion divisibility and inequality
  `Nat.card (AddSubgroup.closure (X : Set G)) * Nat.card (nsmulAddMonoidHom κ).ker ∣
  Nat.card G * κ ^ X.card`.
* `AddCommGroup.natCard_closure_mul_card_ker_nsmul_eq_zmod_two_cube`,
  `AddCommGroup.natCard_closure_mul_card_ker_nsmul_eq_zmod_eight`,
  `AddCommGroup.natCard_closure_mul_card_ker_nsmul_lt_zmod_four_prod_zmod_two`: sharpness and
  strict-inequality witnesses.

## References

* Jasmin Katz, Xiaopan Lian, Alexandru Malekshahian, Andrey Shapiro, *A linear upper bound for
  zero-sum Ramsey numbers of bounded degree graphs*, arXiv:2512.17790 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace AddCommGroup

/-! ### 1. Injective monotonicity of `yehRankCount`, rank, and $p$-group subgroup bounds -/

section PrimePowerSubgroups

private lemma zmod_ringEquivCongr_eq_of_eq {ι : Type*} (w : ι → ℕ)
    (g : ∀ i, ZMod (w i)) {i j : ι} (h : i = j) :
    ZMod.ringEquivCongr (congrArg w h) (g i) = g j := by
  subst h; simp

private lemma zmod_ringEquivCongr_symm_cancel {α : Type*} (w : α → ℕ) (f : ∀ a, ZMod (w a))
    {a b : α} (h : a = b) {m : ℕ} (hm : w a = m) (hm' : m = w b) :
    ZMod.ringEquivCongr hm' (ZMod.ringEquivCongr hm (f a)) = f b := by
  subst h; subst hm; simp

private def piZModCongrLeft {ι κ : Type*} (e : ι ≃ κ) (w : κ → ℕ) :
    (∀ k : κ, ZMod (w k)) ≃+ (∀ i : ι, ZMod (w (e i))) where
  toFun g i := g (e i)
  invFun h k := ZMod.ringEquivCongr (congrArg w (e.apply_symm_apply k)) (h (e.symm k))
  left_inv g := funext fun k ↦ zmod_ringEquivCongr_eq_of_eq w g (e.apply_symm_apply k)
  right_inv h := funext fun i ↦ by
    change ZMod.ringEquivCongr (congrArg w (e.apply_symm_apply (e i))) (h (e.symm (e i))) = h i
    have hi : e.symm (e i) = i := e.symm_apply_apply i
    have hcongr : congrArg w (e.apply_symm_apply (e i)) = congrArg (fun x ↦ w (e x)) hi := rfl
    rw [hcongr]
    exact zmod_ringEquivCongr_eq_of_eq (fun x ↦ w (e x)) h hi
  map_add' _ _ := rfl

private def piZModPadRight {s t : ℕ} (hst : s ≤ t) {p : ℕ} (c : Fin s → ℕ) :
    (∀ j : Fin s, ZMod (p ^ c j)) ≃+
      (∀ i : Fin t, ZMod (p ^ (if hi : i.val < s then c ⟨i.val, hi⟩ else 0))) where
  toFun f i := if hi : i.val < s then
    ZMod.ringEquivCongr (by simp [hi]) (f ⟨i.val, hi⟩) else 0
  invFun g j :=
    ZMod.ringEquivCongr (by simp [j.isLt]) (g ⟨j.val, j.isLt.trans_le hst⟩)
  left_inv f := funext fun j ↦ by
    dsimp only
    split_ifs with h'
    · exact zmod_ringEquivCongr_symm_cancel (fun k : Fin s ↦ p ^ c k) f (Fin.eta j h') _ _
    · exact absurd j.isLt h'
  right_inv g := funext fun i ↦ by
    dsimp only
    split_ifs with hi
    · exact zmod_ringEquivCongr_symm_cancel
        (fun k : Fin t ↦ p ^ (if hk : k.val < s then c ⟨k.val, hk⟩ else 0)) g
        (Fin.ext rfl) _ _
    · have h0 : p ^ (if h' : i.val < s then c ⟨i.val, h'⟩ else 0) = 1 := by simp [hi]
      have : Subsingleton (ZMod (p ^ (if h' : i.val < s then c ⟨i.val, h'⟩ else 0))) :=
        ZMod.subsingleton_iff.mpr h0
      exact Subsingleton.elim _ _
  map_add' f₁ f₂ := funext fun i ↦ by
    by_cases hi : i.val < s <;> simp [hi, map_add]

private lemma prime_eq_of_pi_zmod_prime_pow_embed {κ ι : Type*} [Finite ι]
    {p : ℕ} (hp : p.Prime) {q c₀ : κ → ℕ} (hq : ∀ k, (q k).Prime) (hc₀ : ∀ k, 0 < c₀ k)
    {a : ι → ℕ} (e : (∀ k : κ, ZMod (q k ^ c₀ k)) →+ (∀ i : ι, ZMod (p ^ a i)))
    (he : Function.Injective e) (k : κ) : q k = p := by
  classical
  let _ := Fintype.ofFinite ι
  have : ∀ i, NeZero (p ^ a i) := fun i ↦ ⟨pow_ne_zero (a i) hp.ne_zero⟩
  have : ∀ j, NeZero (q j ^ c₀ j) := fun j ↦ ⟨pow_ne_zero (c₀ j) (hq j).ne_zero⟩
  let M : ℕ := Finset.univ.sup a
  have hkill : p ^ M • (Pi.single (M := fun j : κ ↦ ZMod (q j ^ c₀ j)) k 1) = 0 := by
    apply he
    rw [map_nsmul, map_zero]
    ext i
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
    have hle : a i ≤ M := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  have hcoord : ((p ^ M : ℕ) : ZMod (q k ^ c₀ k)) = 0 := by
    simpa [nsmul_eq_mul, Nat.cast_pow] using congrFun hkill k
  have hdvd : q k ^ c₀ k ∣ p ^ M := (ZMod.natCast_eq_zero_iff _ _).mp hcoord
  have hqp : q k ∣ p ^ M := dvd_trans (dvd_pow_self (q k) (hc₀ k).ne') hdvd
  exact (Nat.prime_dvd_prime_iff_eq (hq k) hp).mp ((hq k).dvd_of_dvd_pow hqp)

/-- **Injective monotonicity of `yehRankCount`**: for finite additive abelian groups $H$ and $G$,
prime $p$, and $e \ge 1$, any injective homomorphism $H \hookrightarrow G$ satisfies
$\mathrm{yehRankCount}(H, p, e) \le \mathrm{yehRankCount}(G, p, e)$. -/
theorem yehRankCount_le_of_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] (f : H →+ G) (hf : Function.Injective f) {p e : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) :
    yehRankCount H p e ≤ yehRankCount G p e := by
  let φ : ulmSubgroup H p (e - 1) → ulmSubgroup G p (e - 1) := fun x ↦
    ⟨f x.val, mem_ulmSubgroup_iff.mpr <| by
      rcases mem_ulmSubgroup_iff.mp x.property with ⟨⟨y, hy⟩, hpx⟩
      exact ⟨⟨f y, by rw [← map_nsmul, hy]⟩, by rw [← map_nsmul, hpx, map_zero]⟩⟩
  have hφ : Function.Injective φ := fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  have hcard := Nat.card_le_card_of_injective φ hφ
  rw [card_ulmSubgroup_eq_pow_yehRankCount H hp he,
    card_ulmSubgroup_eq_pow_yehRankCount G hp he] at hcard
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard

/-- Subgroup monotonicity of `yehRankCount`: for any subgroup $H \le G$ of a finite additive
abelian group, prime $p$, and $e \ge 1$,
$\mathrm{yehRankCount}(H, p, e) \le \mathrm{yehRankCount}(G, p, e)$. -/
theorem yehRankCount_addSubgroup_le {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    yehRankCount H p e ≤ yehRankCount G p e :=
  yehRankCount_le_of_injective H.subtype H.subtype_injective hp he

/-- **Rank of a prime-power product**: for a finite additive abelian group
$K \simeq_+ \prod_{j=0}^{s-1} \mathbb{Z}/p^{c_j}\mathbb{Z}$ with $p$ prime and $c_j \ge 1$,
the minimal generator rank `AddGroup.rank K` equals $s$. -/
theorem rank_eq_of_addEquiv_pi_zmod_prime_pow {K : Type*} [AddCommGroup K] [Finite K]
    {p s : ℕ} (hp : p.Prime) {c : Fin s → ℕ} (hc : ∀ j, 1 ≤ c j)
    (e : K ≃+ ∀ j : Fin s, ZMod (p ^ c j)) :
    AddGroup.rank K = s := by
  let σ : Equiv.Perm (Fin s) := Tuple.sort c
  let c' : Fin s → ℕ := c ∘ σ
  let d : List ℕ := List.ofFn fun j : Fin s ↦ p ^ c' j
  have hd : IsInvariantFactorChain d := by
    rw [isInvariantFactorChain_iff]
    refine ⟨fun x hx ↦ ?_, List.isChain_iff_pairwise.mpr (List.pairwise_ofFn.mpr ?_)⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact one_lt_pow₀ hp.one_lt (Nat.lt_of_lt_of_le zero_lt_one (hc (σ j))).ne'
    · intro i j hij
      exact Nat.pow_dvd_pow p (Tuple.monotone_sort c hij.le)
  have hlen : d.length = s := List.length_ofFn
  have hget : ∀ i : Fin d.length, p ^ c' (Fin.cast hlen i) = d[i] := fun i ↦ by
    dsimp only [d, Fin.cast]
    simp
  have hput : ∀ j : Fin s, d[Fin.cast hlen.symm j] = p ^ c' j := fun j ↦ by
    dsimp only [d, Fin.cast]
    simp
  let e_sort : (∀ j : Fin s, ZMod (p ^ c j)) ≃+ ∀ i : Fin d.length, ZMod d[i] :=
    (piZModCongrLeft σ (fun j ↦ p ^ c j)).trans
      { toFun := fun f i ↦ ZMod.ringEquivCongr (hget i) (f (Fin.cast hlen i))
        invFun := fun g j ↦ ZMod.ringEquivCongr (hput j) (g (Fin.cast hlen.symm j))
        left_inv := fun f ↦ funext fun j ↦
          zmod_ringEquivCongr_symm_cancel (fun k : Fin s ↦ p ^ c' k) f
            (by simp) _ _
        right_inv := fun g ↦ funext fun i ↦
          zmod_ringEquivCongr_symm_cancel (fun k : Fin d.length ↦ d[k]) g
            (Fin.ext (by simp)) _ _
        map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _ }
  have hinv : invariantFactors K = d :=
    (invariantFactors_eq_iff (G := K)).mpr ⟨hd, ⟨e.trans e_sort⟩⟩
  rw [rank_eq_length_invariantFactors K, hinv, hlen]

/-- **Rank of an indexed prime-power product**: for a finite additive abelian group
$K \simeq_+ \prod_{i \in \iota} \mathbb{Z}/p^{c_i}\mathbb{Z}$ with $\iota$ finite, $p$ prime,
and $c_i \ge 1$, `AddGroup.rank K = Fintype.card ι`. -/
theorem rank_eq_card_of_addEquiv_pi_zmod_prime_pow {K ι : Type*} [AddCommGroup K] [Finite K]
    [Fintype ι] {p : ℕ} (hp : p.Prime) {c : ι → ℕ} (hc : ∀ i, 1 ≤ c i)
    (e : K ≃+ ∀ i : ι, ZMod (p ^ c i)) :
    AddGroup.rank K = Fintype.card ι := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  exact rank_eq_of_addEquiv_pi_zmod_prime_pow hp (fun j ↦ hc (σ j))
    (e.trans (piZModCongrLeft σ (fun i ↦ p ^ c i)))

/-- **Sorted elementary-divisor bound for subgroups of finite abelian $p$-groups**: for a prime $p$,
an antitone exponent tuple $a : \mathrm{Fin}\,t \to \mathbb{N}$, and any subgroup
$H \le \prod_{i=0}^{t-1} \mathbb{Z}/p^{a_i}\mathbb{Z}$, there exist $s \le t$ and
an antitone tuple $c : \mathrm{Fin}\,s \to \mathbb{N}$ with $1 \le c_j \le a_j$ and
$H \simeq_+ \prod_{j=0}^{s-1} \mathbb{Z}/p^{c_j}\mathbb{Z}$ (with $s = \mathrm{rk}(H)$). -/
theorem exists_antitone_addEquiv_pi_zmod_prime_pow_le {t p : ℕ} (hp : p.Prime)
    {a : Fin t → ℕ} (ha : Antitone a) (H : AddSubgroup (∀ i : Fin t, ZMod (p ^ a i))) :
    ∃ (s : ℕ) (hst : s ≤ t) (c : Fin s → ℕ),
      Antitone c ∧ (∀ j, 1 ≤ c j) ∧
        (∀ j : Fin s, c j ≤ a ⟨j.val, j.isLt.trans_le hst⟩) ∧
        Nonempty (H ≃+ ∀ j : Fin s, ZMod (p ^ c j)) := by
  classical
  have : ∀ i, NeZero (p ^ a i) := fun i ↦ ⟨pow_ne_zero (a i) hp.ne_zero⟩
  obtain ⟨κ, q, c₀, hκ_fin, hq, hc₀, ⟨e₁⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv H
  have hqp : ∀ k : κ, q k = p := prime_eq_of_pi_zmod_prime_pow_embed hp hq hc₀
    (H.subtype.comp e₁.symm.toAddMonoidHom)
    (H.subtype_injective.comp e₁.symm.injective)
  let _ := Fintype.ofFinite κ
  let s : ℕ := Fintype.card κ
  let σ₀ : Fin s ≃ κ := (Fintype.equivFin κ).symm
  let π : Equiv.Perm (Fin s) := Tuple.sortDesc (c₀ ∘ σ₀)
  let σ : Fin s ≃ κ := π.trans σ₀
  let c : Fin s → ℕ := c₀ ∘ σ
  have hc_anti : Antitone c := Tuple.antitone_sortDesc (c₀ ∘ σ₀)
  have hc_pos : ∀ j : Fin s, 1 ≤ c j := fun j ↦ hc₀ (σ j)
  let e_q : (∀ k : κ, ZMod (q k ^ c₀ k)) ≃+ ∀ k : κ, ZMod (p ^ c₀ k) :=
    AddEquiv.piCongrRight fun k ↦ (ZMod.ringEquivCongr (by rw [hqp k])).toAddEquiv
  let e₂ : H ≃+ ∀ j : Fin s, ZMod (p ^ c j) :=
    e₁.trans (e_q.trans (piZModCongrLeft σ (fun k ↦ p ^ c₀ k)))
  have hst : s ≤ t := by
    have hH1 : yehRankCount H p 1 = s := by
      rw [yehRankCount_congr e₂, yehRankCount_pi_zmod_prime_pow hp c le_rfl]
      rw [Finset.filter_true_of_mem (fun j _ ↦ hc_pos j), Finset.card_univ, Fintype.card_fin]
    have hmono := yehRankCount_le_of_injective H.subtype H.subtype_injective hp le_rfl
    have hG1 : yehRankCount (∀ i : Fin t, ZMod (p ^ a i)) p 1 ≤ t := by
      rw [yehRankCount_pi_zmod_prime_pow hp a le_rfl]
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  have hle : ∀ j : Fin s, c j ≤ a ⟨j.val, j.isLt.trans_le hst⟩ := by
    intro j
    by_contra hlt
    push Not at hlt
    set e : ℕ := c j
    have he : 1 ≤ e := hc_pos j
    have hH_ge : j.val + 1 ≤ yehRankCount H p e := by
      rw [yehRankCount_congr e₂, yehRankCount_pi_zmod_prime_pow hp c he]
      have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun k : Fin s ↦ e ≤ c k) := fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hc_anti (Finset.mem_Iic.mp hk)⟩
      exact (Fin.card_Iic j).symm.trans_le (Finset.card_le_card hsub)
    let j' : Fin t := ⟨j.val, j.isLt.trans_le hst⟩
    have hG_le : yehRankCount (∀ i : Fin t, ZMod (p ^ a i)) p e ≤ j.val := by
      rw [yehRankCount_pi_zmod_prime_pow hp a he]
      have hsub : Finset.univ.filter (fun i : Fin t ↦ e ≤ a i) ⊆ Finset.Iio j' := fun i hi ↦ by
        refine Finset.mem_Iio.mpr ?_
        by_contra hge
        push Not at hge
        exact absurd (lt_of_le_of_lt (Finset.mem_filter.mp hi).2
          (lt_of_le_of_lt (ha hge) hlt)) (lt_irrefl _)
      exact (Finset.card_le_card hsub).trans (by simp [j'])
    have hmono := yehRankCount_le_of_injective H.subtype H.subtype_injective hp he
    omega
  exact ⟨s, hst, c, hc_anti, hc_pos, hle, ⟨e₂⟩⟩

/-- **Elementary-divisor subgroup majorization**: for any finite index type $\iota$, prime $p$,
exponents $a : \iota \to \mathbb{N}$, and subgroup
$H \le \prod_{i \in \iota} \mathbb{Z}/p^{a_i}\mathbb{Z}$, there exist exponents
$b : \iota \to \mathbb{N}$ with $b_i \le a_i$ for all $i$ and
$H \simeq_+ \prod_{i \in \iota} \mathbb{Z}/p^{b_i}\mathbb{Z}$. -/
theorem exists_addEquiv_pi_zmod_pow_le_of_le {ι : Type*} [Finite ι] {p : ℕ} (hp : p.Prime)
    (a : ι → ℕ) (H : AddSubgroup (∀ i : ι, ZMod (p ^ a i))) :
    ∃ b : ι → ℕ, (∀ i, b i ≤ a i) ∧ Nonempty (H ≃+ ∀ i : ι, ZMod (p ^ b i)) := by
  classical
  let _ := Fintype.ofFinite ι
  let t : ℕ := Fintype.card ι
  let σ₀ : Fin t ≃ ι := (Fintype.equivFin ι).symm
  let π : Equiv.Perm (Fin t) := Tuple.sortDesc (a ∘ σ₀)
  let eIdx : Fin t ≃ ι := π.trans σ₀
  let a' : Fin t → ℕ := a ∘ eIdx
  have ha' : Antitone a' := Tuple.antitone_sortDesc (a ∘ σ₀)
  let isoG : (∀ i : ι, ZMod (p ^ a i)) ≃+ ∀ j : Fin t, ZMod (p ^ a' j) :=
    piZModCongrLeft eIdx (fun i ↦ p ^ a i)
  let H' : AddSubgroup (∀ j : Fin t, ZMod (p ^ a' j)) := H.map isoG.toAddMonoidHom
  obtain ⟨s, hst, c, _, _, hle, ⟨eH'⟩⟩ :=
    exists_antitone_addEquiv_pi_zmod_prime_pow_le hp ha' H'
  let b' : Fin t → ℕ := fun j ↦ if hj : j.val < s then c ⟨j.val, hj⟩ else 0
  have hb'_le : ∀ j : Fin t, b' j ≤ a' j := fun j ↦ by
    dsimp only [b']
    split_ifs with hj
    · exact hle ⟨j.val, hj⟩
    · exact Nat.zero_le _
  let eH : H ≃+ H' :=
    { toFun := fun x ↦ ⟨isoG x.val, x.val, x.property, rfl⟩
      invFun := fun y ↦ ⟨isoG.symm y.val, by
        rcases y.property with ⟨x, hx, hxy⟩
        change isoG x = y.val at hxy
        rw [← hxy, isoG.symm_apply_apply]
        exact hx⟩
      left_inv := fun x ↦ Subtype.ext (isoG.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (isoG.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add isoG x.val y.val) }
  let ePad : (∀ j : Fin s, ZMod (p ^ c j)) ≃+ ∀ j : Fin t, ZMod (p ^ b' j) :=
    piZModPadRight hst c
  let b : ι → ℕ := fun i ↦ b' (eIdx.symm i)
  refine ⟨b, fun i ↦ ?_, ⟨eH.trans (eH'.trans (ePad.trans
    (piZModCongrLeft eIdx.symm (fun j ↦ p ^ b' j))))⟩⟩
  calc b i = b' (eIdx.symm i) := rfl
    _ ≤ a' (eIdx.symm i) := hb'_le (eIdx.symm i)
    _ = a i := congrArg a (eIdx.apply_symm_apply i)

/-- **Rank-bounded subgroup cardinality bound in an antitone prime-power product**: if $p$ is prime,
$a : \mathrm{Fin}\,t \to \mathbb{N}$ is antitone, and
$H \le \prod_{i=0}^{t-1} \mathbb{Z}/p^{a_i}\mathbb{Z}$
has minimal generator rank $\mathrm{rk}(H) \le m$, then
$|H| \le p^{\sum_{i < \min(m, t)} a_i}$. -/
theorem natCard_addSubgroup_le_pow_sum_of_antitone_of_rank_le {t p m : ℕ} (hp : p.Prime)
    {a : Fin t → ℕ} (ha : Antitone a) (H : AddSubgroup (∀ i : Fin t, ZMod (p ^ a i)))
    [AddGroup.FG H] (hm : AddGroup.rank H ≤ m) :
    Nat.card H ≤ p ^ (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.val < m), a i) := by
  have : ∀ j, NeZero (p ^ a j) := fun j ↦ ⟨pow_ne_zero (a j) hp.ne_zero⟩
  obtain ⟨s, hst, c, _, hc_pos, hle, ⟨e⟩⟩ :=
    exists_antitone_addEquiv_pi_zmod_prime_pow_le hp ha H
  have hs_rank : AddGroup.rank H = s :=
    rank_eq_of_addEquiv_pi_zmod_prime_pow hp hc_pos e
  have hs_le_m : s ≤ m := hs_rank ▸ hm
  have hcard : Nat.card H = p ^ ∑ j : Fin s, c j := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
    have hne : ∀ j : Fin s, NeZero (p ^ c j) := fun j ↦ ⟨pow_ne_zero (c j) hp.ne_zero⟩
    simp_rw [Nat.card_zmod, Finset.prod_pow_eq_pow_sum]
  rw [hcard]
  refine Nat.pow_le_pow_right hp.pos ?_
  calc ∑ j : Fin s, c j
      ≤ ∑ j : Fin s, a ⟨j.val, j.isLt.trans_le hst⟩ := Finset.sum_le_sum fun j _ ↦ hle j
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.val < s), a i := by
        refine (Finset.sum_nbij (fun j : Fin s ↦ (⟨j.val, j.isLt.trans_le hst⟩ : Fin t))
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext rfl⟩)
          (fun _ _ ↦ rfl))
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.val < m), a i :=
        Finset.sum_le_sum_of_subset fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hs_le_m⟩

/-- **Closure order bound in an antitone prime-power product**: for prime $p$, antitone
$a : \mathrm{Fin}\,t \to \mathbb{N}$, and any finite subset
$X \subseteq \prod_{i=0}^{t-1} \mathbb{Z}/p^{a_i}\mathbb{Z}$,
$|\langle X \rangle| \le p^{\sum_{i < \min(|X|, t)} a_i}$. -/
theorem natCard_closure_pi_zmod_prime_pow_le {t p : ℕ} (hp : p.Prime) {a : Fin t → ℕ}
    (ha : Antitone a) (X : Finset (∀ i : Fin t, ZMod (p ^ a i))) :
    Nat.card (AddSubgroup.closure (X : Set (∀ i : Fin t, ZMod (p ^ a i)))) ≤
      p ^ (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.val < X.card), a i) :=
  natCard_addSubgroup_le_pow_sum_of_antitone_of_rank_le hp ha _
    (AddSubgroup.rank_closure_finset_le_card X)

end PrimePowerSubgroups

/-! ### 2. Primary-part rank bound and the closure–torsion product divisibility -/

section ClosureTorsionBound

private def primaryComponentEquivPrimaryPart {G : Type*} [AddCommGroup G]
    (K : AddSubgroup G) (p : ℕ) :
    primaryComponent K p ≃+ K.primaryPart p where
  toFun x := ⟨⟨x.val.val, mem_primaryComponent.mpr <|
    (mem_primaryComponent.mp x.property).elim fun k hk ↦
      ⟨k, by simpa [Subtype.ext_iff] using congrArg Subtype.val hk⟩⟩,
    (AddSubgroup.mem_primaryPart_iff K p _).mpr x.val.property⟩
  invFun y := ⟨⟨y.val.val, (AddSubgroup.mem_primaryPart_iff K p y.val).mp y.property⟩,
    mem_primaryComponent.mpr <|
      (mem_primaryComponent.mp y.val.property).elim fun k hk ↦ ⟨k, Subtype.ext hk⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma primaryPart_closure_eq_map {G : Type*} [AddCommGroup G] [Finite G]
    (K : AddSubgroup G) {p : ℕ} (hp : p.Prime) (hp_mem : p ∈ (Nat.card G).primeFactors) :
    let p' : (Nat.card G).primeFactors := ⟨p, hp_mem⟩
    let π : G →+ primaryComponent G p :=
      (Pi.evalAddMonoidHom (fun q : (Nat.card G).primeFactors ↦ primaryComponent G q.val) p').comp
        (TauCeti.AddCommGroup.primaryDecomposition G).symm.toAddMonoidHom
    K.primaryPart p = K.map π := by
  intro p' π
  refine le_antisymm ?_ ?_
  · intro y hy
    refine ⟨(y : G), (AddSubgroup.mem_primaryPart_iff K p y).mp hy, ?_⟩
    have hsymm := primaryDecomposition_symm_coe (G := G) p' y
    change ((TauCeti.AddCommGroup.primaryDecomposition G).symm (y : G)) p' = y
    rw [hsymm, Pi.single_eq_same]
  · rintro _ ⟨x, hx, rfl⟩
    rw [AddSubgroup.mem_primaryPart_iff]
    set M := (Nat.card G).factorization p
    set m := Nat.card G / p ^ M
    have hcop : (p ^ M).Coprime m := (Nat.coprime_ordCompl hp Nat.card_pos.ne').pow_left M
    have hbez : ((p ^ M : ℕ) : ℤ) * Int.gcdA ((p ^ M : ℕ) : ℤ) m +
        (m : ℤ) * Int.gcdB ((p ^ M : ℕ) : ℤ) m = 1 := by
      have h := Int.gcd_eq_gcd_ab ((p ^ M : ℕ) : ℤ) (m : ℤ)
      rw [Int.gcd_natCast_natCast, hcop.gcd_eq_one, Nat.cast_one] at h
      exact h.symm
    set t := (TauCeti.AddCommGroup.primaryDecomposition G).symm x
    have hx_sum : x = ∑ q : (Nat.card G).primeFactors, (t q : G) := by
      have h : (TauCeti.AddCommGroup.primaryDecomposition G) t = x :=
        (TauCeti.AddCommGroup.primaryDecomposition G).apply_symm_apply x
      rw [TauCeti.AddCommGroup.primaryDecomposition_apply] at h
      exact h.symm
    let coeff : ℤ := (m : ℤ) * Int.gcdB ((p ^ M : ℕ) : ℤ) m
    have hq_kill : ∀ q : (Nat.card G).primeFactors, q ≠ p' → coeff • (t q : G) = 0 := by
      intro q hqp
      have hq_prime : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
      have hq_dvd_N : q.val ^ (Nat.card G).factorization q.val ∣ Nat.card G :=
        Nat.ordProj_dvd (Nat.card G) q.val
      have hq_cop : (q.val ^ (Nat.card G).factorization q.val).Coprime (p ^ M) :=
        ((Nat.coprime_primes hq_prime hp).mpr fun heq ↦
          hqp (Subtype.ext (heq.trans (rfl : p = p'.val)))).pow _ _
      conv at hq_dvd_N => rhs; rw [← Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) p]
      have hq_dvd_m : q.val ^ (Nat.card G).factorization q.val ∣ m :=
        hq_cop.dvd_of_dvd_mul_left hq_dvd_N
      have htk : q.val ^ (Nat.card G).factorization q.val • (t q : G) = 0 :=
        AddSubgroup.torsionBy.nsmul_iff.mp
          ((primaryComponent_eq_torsionBy_pow_factorization hq_prime).le (t q).property)
      obtain ⟨r, hr⟩ := hq_dvd_m
      have hm_kill : m • (t q : G) = 0 := by
        rw [hr, mul_comm, mul_nsmul', htk, nsmul_zero]
      dsimp only [coeff]
      rw [mul_comm (m : ℤ), mul_zsmul, natCast_zsmul, hm_kill, zsmul_zero]
    have hp_keep : coeff • (t p' : G) = (t p' : G) := by
      have htp_kill : ((p ^ M : ℕ) : ℤ) • (t p' : G) = 0 := by
        have htp : p ^ M • (t p' : G) = 0 :=
          AddSubgroup.torsionBy.nsmul_iff.mp
            ((primaryComponent_eq_torsionBy_pow_factorization hp).le (t p').property)
        exact (natCast_zsmul (t p' : G) (p ^ M)).trans htp
      calc coeff • (t p' : G)
          = (1 - ((p ^ M : ℕ) : ℤ) * Int.gcdA ((p ^ M : ℕ) : ℤ) m) • (t p' : G) := by
              congr 1; linarith
        _ = (1 : ℤ) • (t p' : G) +
              -((((p ^ M : ℕ) : ℤ) * Int.gcdA ((p ^ M : ℕ) : ℤ) m) • (t p' : G)) :=
              sub_zsmul _ _ _
        _ = (t p' : G) +
              -(Int.gcdA ((p ^ M : ℕ) : ℤ) m • (((p ^ M : ℕ) : ℤ) • (t p' : G))) := by
              rw [one_zsmul, mul_comm ((p ^ M : ℕ) : ℤ), mul_zsmul]
        _ = (t p' : G) := by rw [htp_kill, zsmul_zero, neg_zero, add_zero]
    have hcoeff_eq : coeff • x = (π x : G) := by
      conv_lhs => rw [hx_sum, Finset.smul_sum]
      rw [Finset.sum_eq_single p']
      · exact hp_keep
      · intro q _ hqp; exact hq_kill q hqp
      · intro hp_abs; exact absurd (Finset.mem_univ p') hp_abs
    rw [← hcoeff_eq]
    exact K.zsmul_mem hx coeff

/-- **Primary-part minimal generator rank bound**: for any finite additive abelian group $G$,
finite generating subset $X \subseteq G$, and prime $p$, the $p$-primary component of
$\langle X \rangle$ has minimal generator rank at most $|X|$. -/
theorem rank_primaryComponent_closure_le (G : Type*) [AddCommGroup G] [Finite G]
    (X : Finset G) {p : ℕ} (hp : p.Prime) :
    AddGroup.rank (primaryComponent (AddSubgroup.closure (X : Set G)) p) ≤ X.card := by
  classical
  let K : AddSubgroup G := AddSubgroup.closure (X : Set G)
  by_cases hp_dvd : p ∣ Nat.card G
  · have hp_mem : p ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, Nat.card_pos.ne'⟩
    let p' : (Nat.card G).primeFactors := ⟨p, hp_mem⟩
    let π : G →+ primaryComponent G p :=
      (Pi.evalAddMonoidHom (fun q : (Nat.card G).primeFactors ↦ primaryComponent G q.val) p').comp
        (TauCeti.AddCommGroup.primaryDecomposition G).symm.toAddMonoidHom
    have hmap : K.primaryPart p = AddSubgroup.closure ((X.image π : Finset _) : Set _) := by
      rw [primaryPart_closure_eq_map K hp hp_mem, Finset.coe_image, ← AddMonoidHom.map_closure]
    rw [AddGroup.rank_congr (primaryComponentEquivPrimaryPart K p), hmap]
    exact (AddSubgroup.rank_closure_finset_le_card (X.image π)).trans Finset.card_image_le
  · have hK_dvd_G : Nat.card K ∣ Nat.card G := ⟨K.index, (AddSubgroup.card_mul_index K).symm⟩
    have hnd_K : ¬ p ∣ Nat.card K := fun h ↦ hp_dvd (dvd_trans h hK_dvd_G)
    have hbot : primaryComponent K p = ⊥ := primaryComponent_eq_bot_of_not_dvd hp hnd_K
    have : Subsingleton (primaryComponent K p) := by rw [hbot]; infer_instance
    rw [AddGroup.rank_eq_zero]
    exact Nat.zero_le _

private lemma card_nsmulKerSubgroup_pi_zmod_prime_pow_local {ι : Type*} [Fintype ι] {p k : ℕ}
    (hp : p.Prime) (a : ι → ℕ) :
    Nat.card (nsmulKerSubgroup (∀ i : ι, ZMod (p ^ a i)) (p ^ k)) = p ^ ∑ i : ι, min k (a i) := by
  have : ∀ i, NeZero (p ^ a i) := fun i ↦ ⟨pow_ne_zero (a i) hp.ne_zero⟩
  let e : nsmulKerSubgroup (∀ i : ι, ZMod (p ^ a i)) (p ^ k) ≃+
      ∀ i : ι, nsmulKerSubgroup (ZMod (p ^ a i)) (p ^ k) :=
    { toFun := fun x i ↦ ⟨x.val i, mem_nsmulKerSubgroup_iff.mpr
        (congrFun (mem_nsmulKerSubgroup_iff.mp x.property) i)⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).val, mem_nsmulKerSubgroup_iff.mpr
        (funext fun i ↦ mem_nsmulKerSubgroup_iff.mp (f i).property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  rw [Nat.card_congr e.toEquiv, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [nsmulKerSubgroup_def, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]
  rcases le_total k (a i) with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]

private lemma exists_antitone_addEquiv_primaryComponent {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    ∃ (t : ℕ) (a : Fin t → ℕ), Antitone a ∧
      Nonempty (primaryComponent G p ≃+ ∀ i : Fin t, ZMod (p ^ a i)) := by
  classical
  obtain ⟨κ, q, c₀, hκ_fin, hq, hc₀, ⟨e₁⟩⟩ :=
    exists_pi_zmod_prime_pow_pos_addEquiv (primaryComponent G p)
  have hqp : ∀ k : κ, q k = p := fun k ↦ by
    have hqk := hq k
    have : NeZero (q k ^ c₀ k) := ⟨pow_ne_zero (c₀ k) hqk.ne_zero⟩
    let x : primaryComponent G p := e₁.symm (Pi.single (M := fun j : κ ↦ ZMod (q j ^ c₀ j)) k 1)
    obtain ⟨m, hm⟩ := mem_primaryComponent.mp x.property
    have hpm : p ^ m • (Pi.single (M := fun j : κ ↦ ZMod (q j ^ c₀ j)) k 1) = 0 := by
      have h1 : p ^ m • x = 0 := Subtype.ext hm
      have h2 := congrArg e₁ h1
      rw [map_nsmul, map_zero, e₁.apply_symm_apply] at h2
      exact funext fun j ↦ congrFun h2 j
    have hcoord : ((p ^ m : ℕ) : ZMod (q k ^ c₀ k)) = 0 := by
      simpa [nsmul_eq_mul, Nat.cast_pow] using congrFun hpm k
    have hdvd : q k ^ c₀ k ∣ p ^ m := (ZMod.natCast_eq_zero_iff _ _).mp hcoord
    exact (Nat.prime_dvd_prime_iff_eq hqk hp).mp
      (hqk.dvd_of_dvd_pow (dvd_trans (dvd_pow_self (q k) (hc₀ k).ne') hdvd))
  let _ := Fintype.ofFinite κ
  let t : ℕ := Fintype.card κ
  let σ₀ : Fin t ≃ κ := (Fintype.equivFin κ).symm
  let π : Equiv.Perm (Fin t) := Tuple.sortDesc (c₀ ∘ σ₀)
  let σ : Fin t ≃ κ := π.trans σ₀
  let e_q : (∀ k : κ, ZMod (q k ^ c₀ k)) ≃+ ∀ k : κ, ZMod (p ^ c₀ k) :=
    AddEquiv.piCongrRight fun k ↦ (ZMod.ringEquivCongr (by rw [hqp k])).toAddEquiv
  exact ⟨t, c₀ ∘ σ, Tuple.antitone_sortDesc (c₀ ∘ σ₀),
    ⟨e₁.trans (e_q.trans (piZModCongrLeft σ (fun k ↦ p ^ c₀ k)))⟩⟩

private lemma factorization_ker_nsmul_eq {G : Type*} [AddCommGroup G] [Finite G]
    {κ t p : ℕ} (hκ : 0 < κ) (hp : p.Prime) {a : Fin t → ℕ}
    (eG : primaryComponent G p ≃+ ∀ i : Fin t, ZMod (p ^ a i)) :
    (Nat.card (nsmulAddMonoidHom (α := G) κ).ker).factorization p =
      ∑ i : Fin t, min (κ.factorization p) (a i) := by
  let Ker : AddSubgroup G := (nsmulAddMonoidHom (α := G) κ).ker
  have heq₁ : primaryComponent Ker p ≃+ Ker.primaryPart p :=
    primaryComponentEquivPrimaryPart Ker p
  let k : ℕ := κ.factorization p
  let m : ℕ := κ / p ^ k
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hκ.ne'
  have heq₂ : Ker.primaryPart p ≃+ nsmulKerSubgroup (primaryComponent G p) (p ^ k) :=
    { toFun := fun y ↦ ⟨y.val, mem_nsmulKerSubgroup_iff.mpr <| Subtype.ext <| by
        have hyK : κ • (y.val : G) = 0 :=
          (AddSubgroup.mem_primaryPart_iff Ker p y.val).mp y.property
        rw [← Nat.ordProj_mul_ordCompl_eq_self κ p] at hyK
        exact TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent
          hcop hyK y.val.property⟩
      invFun := fun y ↦ ⟨y.val, by
        rw [AddSubgroup.mem_primaryPart_iff]
        change κ • (y.val : G) = 0
        have hyk : p ^ k • (y.val : G) = 0 :=
          congrArg Subtype.val (mem_nsmulKerSubgroup_iff.mp y.property)
        rw [← Nat.ordProj_mul_ordCompl_eq_self κ p, mul_comm, mul_nsmul', hyk, nsmul_zero]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hcard : Nat.card (primaryComponent Ker p) = p ^ ∑ i : Fin t, min k (a i) := by
    rw [Nat.card_congr (heq₁.trans (heq₂.trans (eG.nsmulKerSubgroupCongr (p ^ k)))).toEquiv]
    exact card_nsmulKerSubgroup_pi_zmod_prime_pow_local hp a
  rw [TauCeti.AddCommGroup.natCard_primaryComponent Ker hp] at hcard
  exact Nat.pow_right_injective hp.two_le hcard

/-- **Closure–torsion product divisibility**: for any finite additive abelian group $G$,
positive integer $\kappa > 0$, and finite subset $X \subseteq G$,
$$|\langle X \rangle| \cdot |\ker(\kappa \cdot - : G \to G)| \;\Big|\; |G| \cdot \kappa^{|X|}.$$ -/
theorem natCard_closure_mul_card_ker_nsmul_dvd (G : Type*) [AddCommGroup G] [Finite G]
    {κ : ℕ} (hκ : 0 < κ) (X : Finset G) :
    Nat.card (AddSubgroup.closure (X : Set G)) *
        Nat.card (nsmulAddMonoidHom (α := G) κ).ker ∣
      Nat.card G * κ ^ X.card := by
  classical
  let K : AddSubgroup G := AddSubgroup.closure (X : Set G)
  let Ker : AddSubgroup G := (nsmulAddMonoidHom (α := G) κ).ker
  have hLHS_ne : Nat.card K * Nat.card Ker ≠ 0 := mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  have hRHS_ne : Nat.card G * κ ^ X.card ≠ 0 :=
    mul_ne_zero Nat.card_pos.ne' (pow_ne_zero X.card hκ.ne')
  refine (Nat.factorization_le_iff_dvd hLHS_ne hRHS_ne).mp fun p ↦ ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
      Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero X.card hκ.ne'),
      Nat.factorization_pow]
    change (Nat.card K).factorization p + (Nat.card Ker).factorization p ≤
      (Nat.card G).factorization p + X.card * κ.factorization p
    obtain ⟨t, a, ha, ⟨eG⟩⟩ := exists_antitone_addEquiv_primaryComponent (G := G) hp
    have : ∀ i, NeZero (p ^ a i) := fun i ↦ ⟨pow_ne_zero (a i) hp.ne_zero⟩
    have hvG : (Nat.card G).factorization p = ∑ i : Fin t, a i := by
      have hc : p ^ (Nat.card G).factorization p = p ^ ∑ i : Fin t, a i := by
        rw [← TauCeti.AddCommGroup.natCard_primaryComponent G hp,
          Nat.card_congr eG.toEquiv, Nat.card_pi]
        simp_rw [Nat.card_zmod, Finset.prod_pow_eq_pow_sum]
      exact Nat.pow_right_injective hp.two_le hc
    have hvKer : (Nat.card Ker).factorization p = ∑ i : Fin t, min (κ.factorization p) (a i) :=
      factorization_ker_nsmul_eq hκ hp eG
    have hvK : (Nat.card K).factorization p ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.val < X.card), a i := by
      let H : AddSubgroup (∀ i : Fin t, ZMod (p ^ a i)) :=
        (K.primaryPart p).map eG.toAddMonoidHom
      have heKH : primaryComponent K p ≃+ H :=
        (primaryComponentEquivPrimaryPart K p).trans
          { toFun := fun y ↦ ⟨eG y.val, y.val, y.property, rfl⟩
            invFun := fun z ↦ ⟨eG.symm z.val, by
              rcases z.property with ⟨y, hy, hyz⟩
              change eG y = z.val at hyz
              rw [← hyz, eG.symm_apply_apply]
              exact hy⟩
            left_inv := fun y ↦ Subtype.ext (eG.symm_apply_apply y.val)
            right_inv := fun z ↦ Subtype.ext (eG.apply_symm_apply z.val)
            map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add eG y₁.val y₂.val) }
      have hrankH : AddGroup.rank H ≤ X.card := by
        rw [← AddGroup.rank_congr heKH]
        exact rank_primaryComponent_closure_le G X hp
      have hcardH := natCard_addSubgroup_le_pow_sum_of_antitone_of_rank_le hp ha H hrankH
      rw [← Nat.card_congr heKH.toEquiv,
        TauCeti.AddCommGroup.natCard_primaryComponent K hp] at hcardH
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcardH
    have hsplit : (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.val < X.card), a i) +
        ∑ i : Fin t, min (κ.factorization p) (a i) ≤
        (∑ i : Fin t, a i) + X.card * κ.factorization p := by
      rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      have hpoint : ∀ i : Fin t,
          (if i.val < X.card then a i else 0) + min (κ.factorization p) (a i) ≤
            a i + if i.val < X.card then κ.factorization p else 0 := fun i ↦ by
        split_ifs
        · exact Nat.add_le_add_left (min_le_left _ _) _
        · rw [zero_add, add_zero]; exact min_le_right _ _
      refine (Finset.sum_le_sum fun i _ ↦ hpoint i).trans ?_
      rw [Finset.sum_add_distrib]
      refine Nat.add_le_add_left ?_ _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      have hcard_le : (Finset.univ.filter fun i : Fin t ↦ i.val < X.card).card ≤ X.card := by
        calc (Finset.univ.filter fun i : Fin t ↦ i.val < X.card).card
            ≤ (Finset.range X.card).card :=
              Finset.card_le_card_of_injOn Fin.val
                (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
          _ = X.card := Finset.card_range _
      exact hcard_le
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Closure–torsion product inequality ($\mathbb{N}$ form)**: for any finite additive abelian
group $G$, positive integer $\kappa > 0$, and finite subset $X \subseteq G$,
$|\langle X \rangle| \cdot |\ker(\kappa \cdot -)| \le |G| \cdot \kappa^{|X|}$. -/
theorem natCard_closure_mul_card_ker_nsmul_le (G : Type*) [AddCommGroup G] [Finite G]
    {κ : ℕ} (hκ : 0 < κ) (X : Finset G) :
    Nat.card (AddSubgroup.closure (X : Set G)) *
        Nat.card (nsmulAddMonoidHom (α := G) κ).ker ≤
      Nat.card G * κ ^ X.card :=
  Nat.le_of_dvd (mul_pos Nat.card_pos (pow_pos hκ _))
    (natCard_closure_mul_card_ker_nsmul_dvd G hκ X)

/-- **Closure–torsion quotient inequality ($\mathbb{R}$ form)**: for any finite additive abelian
group $G$, positive integer $\kappa > 0$, and finite subset $X \subseteq G$,
$$|\langle X \rangle| \;\le\; \frac{|G| \cdot \kappa^{|X|}}{|\ker(\kappa \cdot -)|}.$$ -/
theorem natCard_closure_le_mul_pow_div_card_ker_nsmul (G : Type*) [AddCommGroup G] [Finite G]
    {κ : ℕ} (hκ : 0 < κ) (X : Finset G) :
    (Nat.card (AddSubgroup.closure (X : Set G)) : ℝ) ≤
      (Nat.card G : ℝ) * (κ : ℝ) ^ X.card /
        (Nat.card (nsmulAddMonoidHom (α := G) κ).ker : ℝ) := by
  have hker_pos : (0 : ℝ) < (Nat.card (nsmulAddMonoidHom (α := G) κ).ker : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  rw [le_div_iff₀ hker_pos]
  exact_mod_cast natCard_closure_mul_card_ker_nsmul_le G hκ X

end ClosureTorsionBound

/-! ### 3. Sharpness and strict-inequality witnesses -/

section SharpnessWitnesses

private lemma natCard_zmultiples_zmod_two_cube :
    Nat.card
      (AddSubgroup.closure ({((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2)} : Set _)) = 2 := by
  rw [← AddSubgroup.zmultiples_eq_closure, Nat.card_zmultiples]
  refine (addOrderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm hpos ↦ ?_⟩
  have hm1 : m = 1 := by omega
  subst hm1
  decide

/-- **Sharpness witness at the torsion-kernel extreme**: in
$G = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ with
$\kappa = 2$ and $X = \{(1, 0, 0)\}$, we have $|\langle X \rangle| = 2$,
$|\ker(2 \cdot -)| = |G| = 8$, and equality $2 \cdot 8 = 8 \cdot 2^1$ in
`natCard_closure_mul_card_ker_nsmul_le`. -/
theorem natCard_closure_mul_card_ker_nsmul_eq_zmod_two_cube :
    let X : Finset (ZMod 2 × ZMod 2 × ZMod 2) := {(1, 0, 0)}
    Nontrivial (ZMod 2 × ZMod 2 × ZMod 2) ∧
      Nat.card (AddSubgroup.closure (X : Set (ZMod 2 × ZMod 2 × ZMod 2))) = 2 ∧
      Nat.card (nsmulAddMonoidHom (α := ZMod 2 × ZMod 2 × ZMod 2) 2).ker = 8 ∧
      Nat.card (AddSubgroup.closure (X : Set (ZMod 2 × ZMod 2 × ZMod 2))) *
          Nat.card (nsmulAddMonoidHom (α := ZMod 2 × ZMod 2 × ZMod 2) 2).ker =
        Nat.card (ZMod 2 × ZMod 2 × ZMod 2) * 2 ^ X.card := by
  intro X
  have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
  have hker_top : (nsmulAddMonoidHom (α := ZMod 2 × ZMod 2 × ZMod 2) 2).ker = ⊤ := by
    ext x
    simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, AddSubgroup.mem_top, iff_true]
    ext <;> simp [two_smul, htwo]
  have hcl : Nat.card (AddSubgroup.closure (X : Set (ZMod 2 × ZMod 2 × ZMod 2))) = 2 := by
    simpa [X] using natCard_zmultiples_zmod_two_cube
  have hker : Nat.card (nsmulAddMonoidHom (α := ZMod 2 × ZMod 2 × ZMod 2) 2).ker = 8 := by
    rw [hker_top, AddSubgroup.card_top, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  refine ⟨inferInstance, hcl, hker, ?_⟩
  have hG : Nat.card (ZMod 2 × ZMod 2 × ZMod 2) = 8 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  rw [hcl, hker, hG]
  simp [X]

/-- **Sharpness witness at the cyclic extreme**: in $G = \mathbb{Z}/8\mathbb{Z}$ with $\kappa = 2$
and $X = \{1\}$, we have $|\langle X \rangle| = 8$, $|\ker(2 \cdot -)| = 2$, and equality
$8 \cdot 2 = 8 \cdot 2^1$ in `natCard_closure_mul_card_ker_nsmul_le`. -/
theorem natCard_closure_mul_card_ker_nsmul_eq_zmod_eight :
    let X : Finset (ZMod 8) := {1}
    Nontrivial (ZMod 8) ∧
      Nat.card (AddSubgroup.closure (X : Set (ZMod 8))) = 8 ∧
      Nat.card (nsmulAddMonoidHom (α := ZMod 8) 2).ker = 2 ∧
      Nat.card (AddSubgroup.closure (X : Set (ZMod 8))) *
          Nat.card (nsmulAddMonoidHom (α := ZMod 8) 2).ker =
        Nat.card (ZMod 8) * 2 ^ X.card := by
  intro X
  have : Nontrivial (ZMod 8) := ZMod.nontrivial_iff.mpr (by decide)
  have hcl_top : AddSubgroup.closure (X : Set (ZMod 8)) = ⊤ := by
    rw [Finset.coe_singleton, ← AddSubgroup.zmultiples_eq_closure, eq_top_iff]
    intro x _
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨k, by simp⟩
  have hcl : Nat.card (AddSubgroup.closure (X : Set (ZMod 8))) = 8 := by
    rw [hcl_top, AddSubgroup.card_top, Nat.card_zmod]
  have hker : Nat.card (nsmulAddMonoidHom (α := ZMod 8) 2).ker = 2 := by
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]
    decide
  refine ⟨this, hcl, hker, ?_⟩
  rw [hcl, hker, Nat.card_zmod]
  simp [X]

/-- **Strict-inequality witness**: in $G = \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$
with $\kappa = 2$ and $X = \{(0, 1)\}$, $|\langle X \rangle| \cdot |\ker(2 \cdot -)| = 2 \cdot 4
= 8 < 16 = |G| \cdot 2^{|X|}$. -/
theorem natCard_closure_mul_card_ker_nsmul_lt_zmod_four_prod_zmod_two :
    let X : Finset (ZMod 4 × ZMod 2) := {(0, 1)}
    Nat.card (AddSubgroup.closure (X : Set (ZMod 4 × ZMod 2))) = 2 ∧
      Nat.card (nsmulAddMonoidHom (α := ZMod 4 × ZMod 2) 2).ker = 4 ∧
      Nat.card (AddSubgroup.closure (X : Set (ZMod 4 × ZMod 2))) *
          Nat.card (nsmulAddMonoidHom (α := ZMod 4 × ZMod 2) 2).ker <
        Nat.card (ZMod 4 × ZMod 2) * 2 ^ X.card := by
  intro X
  have hcl : Nat.card (AddSubgroup.closure (X : Set (ZMod 4 × ZMod 2))) = 2 := by
    rw [Finset.coe_singleton, ← AddSubgroup.zmultiples_eq_closure, Nat.card_zmultiples]
    refine (addOrderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm hpos ↦ ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    decide
  have heq : (nsmulAddMonoidHom (α := ZMod 4 × ZMod 2) 2).ker ≃
      (nsmulAddMonoidHom (α := ZMod 4) 2).ker × (nsmulAddMonoidHom (α := ZMod 2) 2).ker :=
    { toFun := fun x ↦
        (⟨x.val.1, congrArg Prod.fst x.property⟩, ⟨x.val.2, congrArg Prod.snd x.property⟩)
      invFun := fun p ↦ ⟨(p.1.val, p.2.val), Prod.ext p.1.property p.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hker : Nat.card (nsmulAddMonoidHom (α := ZMod 4 × ZMod 2) 2).ker = 4 := by
    rw [Nat.card_congr heq, Nat.card_prod,
      IsAddCyclic.card_nsmulAddMonoidHom_ker, IsAddCyclic.card_nsmulAddMonoidHom_ker,
      Nat.card_zmod, Nat.card_zmod]
    decide
  refine ⟨hcl, hker, ?_⟩
  rw [hcl, hker, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  simp [X]

end SharpnessWitnesses

end AddCommGroup

end
