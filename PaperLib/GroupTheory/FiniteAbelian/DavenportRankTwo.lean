module

public import PaperLib.GroupTheory.FiniteAbelian.Olson

import TauCeti.Data.ZMod.ChineseRemainder
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.GroupTheory.Rank

/-!
# Davenport's Constant of Finite Abelian Groups of Rank at Most Two

This module proves unconditionally that Davenport's constant $D(G)$ coincides with the
invariant-factor zero-sum bound $D^*(G) = 1 + \sum_{i=1}^r (d_i - 1)$ for every finite abelian
group $G$ of minimal generator rank at most $2$ (Olson, 1969; van Emde Boas–Kruyswijk, 1969),
together with the divisibility-chain cyclic-product formula
$D(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1$ ($n_1 \mid n_2$),
the general binary cyclic-product formula via $\gcd$ and $\mathrm{lcm}$, and the multiplicative
counterpart for `CommGroup`.

## Main declarations

* `AddCommGroup.exists_nonempty_zero_sum_card_le_prime_zmod_prod`: bounded-length zero-sum theorem
  $\eta(\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}) \le 3p - 2$ for prime $p$.
* `AddCommGroup.davenportConstant_zmod_prod_zmod_of_dvd`: exact Davenport constant
  $D(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1$ for $0 < n_1$,
  $0 < n_2$, and $n_1 \mid n_2$.
* `AddCommGroup.davenportConstant_zmod_prod_zmod`: exact Davenport constant
  $D(\mathbb{Z}/a\mathbb{Z} \times \mathbb{Z}/b\mathbb{Z}) = \gcd(a, b) + \mathrm{lcm}(a, b) - 1$
  for $0 < a$ and $0 < b$.
* `AddCommGroup.davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two`:
  $D(G) = D^*(G)$ for every finite additive abelian group $G$ with $\mathrm{rk}(G) \le 2$.
* `CommGroup.davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two`:
  multiplicative counterpart for every finite commutative group $G$ with $\mathrm{rk}(G) \le 2$.
* `AddCommGroup.davenportConstant_zmod_two_prod_zmod_six`: composite rank-$2$ witness
  $D(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}) = 7$.

## References

* Guoqing Wang, *Disproving Conjectures on the Davenport and Narkiewicz Constants*,
  arXiv:2609.29878 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace AddCommGroup

/-! ### 1. Bounded-length zero sums in $\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ -/

private lemma fin_embedding_of_card_le {α : Type*} {s : Finset α} {m : ℕ} (hm : m ≤ s.card) :
    ∃ e : Fin m ↪ α, ∀ i, e i ∈ s := by
  let σ : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨(Fin.castLEEmb hm).trans (σ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩), ?_⟩
  intro i
  exact (σ (Fin.castLE hm i)).property

private lemma davenportConstant_zmod_prime_prod_le {p : ℕ} (hp : p.Prime) :
    davenportConstant (ZMod p × ZMod p) ≤ 2 * p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have h := davenportConstant_zmod_prime_pow_prod hp 1 1
  rw [pow_one] at h
  omega

/-- For every prime $p$ and sequence $g : \mathrm{Fin}\,(3p - 2) \to \mathbb{Z}/p\mathbb{Z} \times
\mathbb{Z}/p\mathbb{Z}$, there exists a nonempty subset $S \subseteq \mathrm{Fin}\,(3p - 2)$ of
cardinality $|S| \le p$ such that $\sum_{i \in S} g_i = 0$
(that is, $\eta(\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}) \le 3p - 2$). -/
theorem exists_nonempty_zero_sum_card_le_prime_zmod_prod {p : ℕ} (hp : p.Prime)
    (g : Fin (3 * p - 2) → ZMod p × ZMod p) :
    ∃ S : Finset (Fin (3 * p - 2)), S.Nonempty ∧ S.card ≤ p ∧ ∑ i ∈ S, g i = 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  have : NeZero p := ⟨hp.ne_zero⟩
  let g' : Fin (3 * p - 2) → (Fin 3 → ZMod p) := fun i ↦ ![(g i).1, (g i).2, 1]
  have hd3 : davenportConstant (Fin 3 → ZMod p) ≤ 3 * p - 2 := by
    have h := davenportConstant_pi_zmod_prime_pow hp (fun _ : Fin 3 ↦ 1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    rw [pow_one] at h
    omega
  obtain ⟨S, hSne, hSsum'⟩ := AddCommMonoid.not_isZeroSumFree_iff.mp
    (not_isZeroSumFree_of_davenportConstant_le hd3 g')
  have hSsum : ∑ i ∈ S, g i = 0 := by
    ext
    · simpa [g', Prod.fst_sum] using congrFun hSsum' 0
    · simpa [g', Prod.snd_sum] using congrFun hSsum' 1
  have hScard_zmod : (S.card : ZMod p) = 0 := by
    simpa [g'] using congrFun hSsum' 2
  have hdvd : p ∣ S.card := (ZMod.natCast_eq_zero_iff S.card p).mp hScard_zmod
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hSle : S.card ≤ 3 * p - 2 :=
    (Finset.card_le_univ S).trans_eq (Fintype.card_fin (3 * p - 2))
  obtain ⟨k, hk⟩ := hdvd
  have hk_cases : k = 1 ∨ k = 2 := by
    rcases k with _ | _ | _ | k
    · rw [mul_zero] at hk; omega
    · left; rfl
    · right; rfl
    · exfalso
      have hge : 3 * p ≤ S.card := by rw [hk]; nlinarith
      omega
  rcases hk_cases with rfl | rfl
  · refine ⟨S, hSne, ?_, hSsum⟩
    rw [hk, mul_one]
  · obtain ⟨x, hx⟩ := hSne
    let R := S.erase x
    have hRcard : 2 * p - 1 ≤ R.card := by
      rw [Finset.card_erase_of_mem hx, hk, mul_comm]
    obtain ⟨emb, hemb⟩ := fin_embedding_of_card_le hRcard
    obtain ⟨T₀, hT₀ne, hT₀sum⟩ := AddCommMonoid.not_isZeroSumFree_iff.mp
      (not_isZeroSumFree_of_davenportConstant_le (davenportConstant_zmod_prime_prod_le hp)
        (fun j ↦ g (emb j)))
    let T : Finset (Fin (3 * p - 2)) := T₀.map emb
    have hTne : T.Nonempty := Finset.map_nonempty.mpr hT₀ne
    have hTsubR : T ⊆ R := fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩
      exact hemb j
    have hTsubS : T ⊆ S := hTsubR.trans (Finset.erase_subset x S)
    have hTsum : ∑ i ∈ T, g i = 0 := by
      simpa [T, Finset.sum_map] using hT₀sum
    have hx_notMem_T : x ∉ T := fun hxT ↦ (Finset.mem_erase.mp (hTsubR hxT)).1 rfl
    have hSdiff_ne : (S \ T).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx_notMem_T⟩⟩
    have hSdiff_sum : ∑ i ∈ S \ T, g i = 0 := by
      have hsplit := Finset.sum_sdiff hTsubS (f := g)
      rw [hTsum, add_zero, hSsum] at hsplit
      exact hsplit
    have hcard_add : (S \ T).card + T.card = 2 * p := by
      rw [Finset.card_sdiff_add_card_eq_card hTsubS, hk, mul_comm]
    rcases le_total T.card p with hTle | hTge
    · exact ⟨T, hTne, hTle, hTsum⟩
    · exact ⟨S \ T, hSdiff_ne, by omega, hSdiff_sum⟩

/-! ### 2. Exact Davenport constant of $\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}$ -/

private def prodCastHom (p m₁ m₂ : ℕ) :
    ZMod (m₁ * p) × ZMod (m₂ * p) →+ ZMod p × ZMod p :=
  ((ZMod.castHom (dvd_mul_left p m₁) (ZMod p)).toAddMonoidHom.comp (.fst _ _)).prod
    ((ZMod.castHom (dvd_mul_left p m₂) (ZMod p)).toAddMonoidHom.comp (.snd _ _))

private noncomputable def zmodProdMulCastKerEquiv {p m₁ m₂ : ℕ} (hp : p ≠ 0) :
    ZMod m₁ × ZMod m₂ ≃+ (prodCastHom p m₁ m₂).ker :=
  AddEquiv.ofBijective
    (((ZMod.mulCastHom p (rfl : m₁ * p = m₁ * p)).comp (.fst _ _)).prod
      ((ZMod.mulCastHom p (rfl : m₂ * p = m₂ * p)).comp (.snd _ _)) |>.codRestrict
        (prodCastHom p m₁ m₂).ker fun x ↦ by
          rw [AddMonoidHom.mem_ker]
          ext <;> simp [prodCastHom])
    ⟨fun x y hxy ↦ by
      have hval := congrArg Subtype.val hxy
      exact Prod.ext
        (ZMod.mulCastHom_injective p rfl hp (congrArg Prod.fst hval))
        (ZMod.mulCastHom_injective p rfl hp (congrArg Prod.snd hval)),
     fun ⟨⟨y₁, y₂⟩, hy⟩ ↦ by
      rw [AddMonoidHom.mem_ker] at hy
      obtain ⟨x₁, hx₁⟩ := (ZMod.exact_mulCastHom_castHom p (rfl : m₁ * p = m₁ * p) y₁).mp
        (congrArg Prod.fst hy)
      obtain ⟨x₂, hx₂⟩ := (ZMod.exact_mulCastHom_castHom p (rfl : m₂ * p = m₂ * p) y₂).mp
        (congrArg Prod.snd hy)
      exact ⟨(x₁, x₂), Subtype.ext (Prod.ext hx₁ hx₂)⟩⟩

private lemma pairwise_disjoint_snoc {n : ℕ} {α : Type*} [DecidableEq α]
    {I₀ : Fin n → Finset α} {S : Finset α}
    (hdisj₀ : Pairwise (Function.onFun Disjoint I₀))
    (hS : Disjoint S (Finset.univ.biUnion I₀)) :
    Pairwise (Function.onFun Disjoint (Fin.snoc I₀ S)) := by
  intro j₁ j₂ hne
  induction j₁ using Fin.lastCases with
  | last =>
    induction j₂ using Fin.lastCases with
    | last => exact (hne rfl).elim
    | cast j₂ =>
      simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
      exact hS.mono_right (Finset.subset_biUnion_of_mem I₀ (Finset.mem_univ j₂))
  | cast j₁ =>
    induction j₂ using Fin.lastCases with
    | last =>
      simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
      exact (hS.mono_right (Finset.subset_biUnion_of_mem I₀ (Finset.mem_univ j₁))).symm
    | cast j₂ =>
      simp only [Function.onFun, Fin.snoc_castSucc]
      exact hdisj₀ (fun h ↦ hne (congrArg Fin.castSucc h))

private lemma exists_disjoint_short_zero_sums {p L : ℕ} (hp : p.Prime)
    (φg : Fin L → ZMod p × ZMod p) :
    ∀ t : ℕ, t * p + (2 * p - 2) ≤ L →
      ∃ I : Fin t → Finset (Fin L),
        Pairwise (Function.onFun Disjoint I) ∧
        (∀ j, (I j).Nonempty ∧ (I j).card ≤ p ∧ ∑ i ∈ I j, φg i = 0) ∧
        (Finset.univ.biUnion I).card ≤ t * p := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | succ t ih =>
    intro ht
    have hp2 : 2 ≤ p := hp.two_le
    have ht' : t * p + (2 * p - 2) ≤ L := by
      have : t * p + p = (t + 1) * p := by ring
      omega
    obtain ⟨I₀, hdisj₀, hprop₀, hcard₀⟩ := ih ht'
    let U : Finset (Fin L) := Finset.univ.biUnion I₀
    let R : Finset (Fin L) := Finset.univ \ U
    have hUcard : U.card ≤ t * p := hcard₀
    have hRcard : 3 * p - 2 ≤ R.card := by
      have h1 : R.card + U.card = L := by
        simpa [R] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
      have hmul : (t + 1) * p = t * p + p := by ring
      omega
    obtain ⟨embR, hembR⟩ := fin_embedding_of_card_le hRcard
    obtain ⟨S₀, hS₀ne, hS₀card, hS₀sum⟩ :=
      exists_nonempty_zero_sum_card_le_prime_zmod_prod hp (fun k ↦ φg (embR k))
    let S : Finset (Fin L) := S₀.map embR
    have hSdisjU : Disjoint S U :=
      Finset.disjoint_left.mpr fun x hxS hxU ↦ by
        rcases Finset.mem_map.mp hxS with ⟨k, _, rfl⟩
        exact (Finset.mem_sdiff.mp (hembR k)).2 hxU
    refine ⟨Fin.snoc I₀ S, pairwise_disjoint_snoc hdisj₀ hSdisjU, ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact ⟨Finset.map_nonempty.mpr hS₀ne, (Finset.card_map embR).trans_le hS₀card,
          by simpa [S, Finset.sum_map] using hS₀sum⟩
      | cast j =>
        simpa using hprop₀ j
    · have hbi : Finset.univ.biUnion (Fin.snoc I₀ S) = U ∪ S := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ',
          Fin.snoc_castSucc, Fin.snoc_last, Finset.mem_union, U, or_comm]
      rw [hbi]
      have hScard : S.card ≤ p := (Finset.card_map embR).trans_le hS₀card
      calc (U ∪ S).card ≤ U.card + S.card := Finset.card_union_le U S
        _ ≤ t * p + p := Nat.add_le_add hUcard hScard
        _ = (t + 1) * p := by ring

private theorem davenportConstant_zmod_prod_zmod_le_of_dvd :
    ∀ {n₁ n₂ : ℕ}, 0 < n₁ → 0 < n₂ → n₁ ∣ n₂ →
      davenportConstant (ZMod n₁ × ZMod n₂) ≤ n₁ + n₂ - 1 := by
  intro n₁
  induction n₁ using Nat.strongRecOn with
  | ind n₁ ih =>
    intro n₂ hn₁ hn₂ hdvd
    have : NeZero n₁ := ⟨hn₁.ne'⟩
    have : NeZero n₂ := ⟨hn₂.ne'⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn₁) with rfl | hn₁_gt
    · rw [davenportConstant_congr AddEquiv.uniqueProd, davenportConstant_zmod]
      omega
    · let p := n₁.minFac
      have hp : p.Prime := Nat.minFac_prime hn₁_gt.ne'
      have hp2 : 2 ≤ p := hp.two_le
      have : NeZero p := ⟨hp.ne_zero⟩
      have hp_dvd_n₁ : p ∣ n₁ := Nat.minFac_dvd n₁
      have hp_dvd_n₂ : p ∣ n₂ := dvd_trans hp_dvd_n₁ hdvd
      let m₁ := n₁ / p
      let m₂ := n₂ / p
      have hm₁_mul : m₁ * p = n₁ := Nat.div_mul_cancel hp_dvd_n₁
      have hm₂_mul : m₂ * p = n₂ := Nat.div_mul_cancel hp_dvd_n₂
      have hm₁_pos : 0 < m₁ := by
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hm₁_mul; omega
      have hm₂_pos : 0 < m₂ := by
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hm₂_mul; omega
      have hm₁_lt : m₁ < n₁ := Nat.div_lt_self hn₁ hp.one_lt
      have hm_dvd : m₁ ∣ m₂ := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, Nat.eq_of_mul_eq_mul_right hp.pos ?_⟩
        rw [mul_right_comm, hm₁_mul, ← hq, hm₂_mul]
      have : NeZero m₁ := ⟨hm₁_pos.ne'⟩
      have : NeZero m₂ := ⟨hm₂_pos.ne'⟩
      have : NeZero (m₁ * p) := ⟨(hm₁_mul ▸ hn₁).ne'⟩
      have : NeZero (m₂ * p) := ⟨(hm₂_mul ▸ hn₂).ne'⟩
      have hIH : davenportConstant (ZMod m₁ × ZMod m₂) ≤ m₁ + m₂ - 1 :=
        ih m₁ hm₁_lt hm₁_pos hm₂_pos hm_dvd
      let eqvMod : ZMod n₁ × ZMod n₂ ≃+ ZMod (m₁ * p) × ZMod (m₂ * p) :=
        (ZMod.ringEquivCongr hm₁_mul.symm).toAddEquiv.prodCongr
          (ZMod.ringEquivCongr hm₂_mul.symm).toAddEquiv
      rw [davenportConstant_congr eqvMod, ← hm₁_mul, ← hm₂_mul]
      set L := m₁ * p + m₂ * p - 1
      have hL_pos : 0 < L := by
        have : 1 ≤ m₁ * p := Nat.mul_pos hm₁_pos hp.pos
        have : 1 ≤ m₂ * p := Nat.mul_pos hm₂_pos hp.pos
        omega
      rw [davenportConstant_le_iff hL_pos]
      intro g hg
      let φ := prodCastHom p m₁ m₂
      let N := m₁ + m₂ - 2
      have hNp_eq : N * p + 2 * p = m₁ * p + m₂ * p := by
        have hN : N + 2 = m₁ + m₂ := by omega
        calc N * p + 2 * p = (N + 2) * p := by ring
          _ = (m₁ + m₂) * p := by rw [hN]
          _ = m₁ * p + m₂ * p := by ring
      have hL_eq : N * p + (2 * p - 1) = L := by
        have : 2 * p ≤ m₁ * p + m₂ * p := by nlinarith
        omega
      obtain ⟨I₀, hdisj₀, hprop₀, hcard₀⟩ :=
        exists_disjoint_short_zero_sums hp (fun i ↦ φ (g i)) N (by omega)
      let U : Finset (Fin L) := Finset.univ.biUnion I₀
      let R : Finset (Fin L) := Finset.univ \ U
      have hUcard : U.card ≤ N * p := hcard₀
      have hRcard : 2 * p - 1 ≤ R.card := by
        have h1 : R.card + U.card = L := by
          simpa [R] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
        omega
      obtain ⟨embR, hembR⟩ := fin_embedding_of_card_le hRcard
      obtain ⟨T₀, hT₀ne, hT₀sum⟩ := AddCommMonoid.not_isZeroSumFree_iff.mp
        (not_isZeroSumFree_of_davenportConstant_le (davenportConstant_zmod_prime_prod_le hp)
          (fun j ↦ φ (g (embR j))))
      let S_last : Finset (Fin L) := T₀.map embR
      have hSlast_ne : S_last.Nonempty := Finset.map_nonempty.mpr hT₀ne
      have hSlast_sum : ∑ i ∈ S_last, φ (g i) = 0 := by
        simpa [S_last, Finset.sum_map] using hT₀sum
      have hSlast_disj : Disjoint S_last U :=
        Finset.disjoint_left.mpr fun x hxS hxU ↦ by
          rcases Finset.mem_map.mp hxS with ⟨j, _, rfl⟩
          exact (Finset.mem_sdiff.mp (hembR j)).2 hxU
      let B : Fin (N + 1) → Finset (Fin L) := Fin.snoc I₀ S_last
      have hB_disj : Pairwise (Function.onFun Disjoint B) :=
        pairwise_disjoint_snoc hdisj₀ hSlast_disj
      have hB_ne : ∀ j, (B j).Nonempty := by
        intro j
        induction j using Fin.lastCases with
        | last => simpa [B] using hSlast_ne
        | cast j₀ => simpa [B] using (hprop₀ j₀).1
      have hB_ker : ∀ j, ∑ i ∈ B j, g i ∈ φ.ker := by
        intro j
        rw [AddMonoidHom.mem_ker, map_sum]
        induction j using Fin.lastCases with
        | last => simpa [B] using hSlast_sum
        | cast j₀ => simpa [B] using (hprop₀ j₀).2.2
      let bKer : Fin (N + 1) → φ.ker := fun j ↦ ⟨∑ i ∈ B j, g i, hB_ker j⟩
      have hdKer : davenportConstant φ.ker ≤ N + 1 := by
        rw [← davenportConstant_congr (zmodProdMulCastKerEquiv hp.ne_zero)]
        omega
      obtain ⟨W, ⟨w₀, hw₀⟩, hWsum⟩ := AddCommMonoid.not_isZeroSumFree_iff.mp
        (not_isZeroSumFree_of_davenportConstant_le hdKer bKer)
      let S_total : Finset (Fin L) := W.biUnion B
      obtain ⟨i₀, hi₀⟩ := hB_ne w₀
      have hStotal_ne : S_total.Nonempty :=
        ⟨i₀, Finset.mem_biUnion.mpr ⟨w₀, hw₀, hi₀⟩⟩
      have hStotal_sum : ∑ i ∈ S_total, g i = 0 := by
        have hpw : (W : Set (Fin (N + 1))).PairwiseDisjoint B :=
          fun j₁ _ j₂ _ hne ↦ hB_disj hne
        rw [Finset.sum_biUnion hpw]
        have hcoe := congrArg (φ.ker.subtype) hWsum
        simpa [bKer, map_sum] using hcoe
      exact AddCommMonoid.isZeroSumFree_iff.mp hg S_total hStotal_ne hStotal_sum

/-- **Olson–van Emde Boas–Kruyswijk theorem for divisibility-chain binary products**: for positive
integers $n_1, n_2 > 0$ with $n_1 \mid n_2$,
$D(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1$. -/
theorem davenportConstant_zmod_prod_zmod_of_dvd {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hdvd : n₁ ∣ n₂) :
    davenportConstant (ZMod n₁ × ZMod n₂) = n₁ + n₂ - 1 := by
  have : NeZero n₁ := ⟨hn₁.ne'⟩
  have : NeZero n₂ := ⟨hn₂.ne'⟩
  refine le_antisymm (davenportConstant_zmod_prod_zmod_le_of_dvd hn₁ hn₂ hdvd) ?_
  have hlow := add_davenportConstant_sub_one_le_prod (ZMod n₁) (ZMod n₂)
  rwa [davenportConstant_zmod, davenportConstant_zmod] at hlow

/-- Exact Davenport constant of an arbitrary finite binary cyclic product: for $0 < a$ and
$0 < b$, $D(\mathbb{Z}/a\mathbb{Z} \times \mathbb{Z}/b\mathbb{Z}) =
\gcd(a, b) + \mathrm{lcm}(a, b) - 1$. -/
theorem davenportConstant_zmod_prod_zmod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    davenportConstant (ZMod a × ZMod b) = Nat.gcd a b + Nat.lcm a b - 1 := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hl : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have : NeZero (Nat.gcd a b) := ⟨hg.ne'⟩
  have : NeZero (Nat.lcm a b) := ⟨hl.ne'⟩
  obtain ⟨e⟩ := ZMod.nonempty_ringEquiv_gcd_lcm a b
  rw [davenportConstant_congr e.toAddEquiv]
  exact davenportConstant_zmod_prod_zmod_of_dvd hg hl
    (dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b))

/-! ### 3. Exactness of $D^*(G)$ for finite abelian groups of rank at most two -/

private def piTwoAddEquivProd (a b : ℕ) :
    (∀ i : Fin [a, b].length, ZMod [a, b][i]) ≃+ ZMod a × ZMod b where
  toFun f := (f ⟨0, by simp⟩, f ⟨1, by simp⟩)
  invFun p := fun i ↦ match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv f := funext fun i ↦ by
    rcases i with ⟨_ | _ | n, hi⟩
    · rfl
    · rfl
    · simp at hi
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_add' f g := Prod.ext (Pi.add_apply f g ⟨0, by simp⟩) (Pi.add_apply f g ⟨1, by simp⟩)

private lemma rank_eq_length_invariantFactors (G : Type*) [AddCommGroup G] [Finite G] :
    AddGroup.rank G = (TauCeti.AddCommGroup.invariantFactors G).length := by
  rcases hEq : TauCeti.AddCommGroup.invariantFactors G with _ | ⟨d₁, rest⟩
  · have : Subsingleton G := TauCeti.AddCommGroup.invariantFactors_eq_nil_iff.mp hEq
    simp [AddGroup.rank_eq_zero]
  · obtain ⟨hpw, hgt, ⟨eG⟩⟩ := TauCeti.AddCommGroup.invariantFactors_eq_iff.mp hEq
    have : ∀ i : Fin (d₁ :: rest).length, NeZero (d₁ :: rest)[i] :=
      fun i ↦ ⟨(Nat.zero_lt_one.trans (hgt _ (List.getElem_mem i.isLt))).ne'⟩
    have hd₁ : 1 < d₁ := hgt d₁ (by simp)
    set p := d₁.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : ∀ i : Fin (d₁ :: rest).length, p ∣ (d₁ :: rest)[i] := by
      intro i
      rcases i with ⟨_ | k, hk⟩
      · exact Nat.minFac_dvd d₁
      · exact dvd_trans (Nat.minFac_dvd d₁)
          ((List.pairwise_cons.mp hpw).1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hk)))
    rw [AddGroup.rank_congr eG, AddGroup.rank_pi_zmod _ hp hpd, Fintype.card_fin]

/-- **Olson–van Emde Boas–Kruyswijk rank-at-most-two theorem**: for every finite additive abelian
group $G$ of minimal generator rank $\mathrm{rk}(G) \le 2$, Davenport's constant equals the
invariant-factor zero-sum bound: $D(G) = D^*(G)$. -/
theorem davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two
    {G : Type*} [AddCommGroup G] [Finite G] (hr : AddGroup.rank G ≤ 2) :
    davenportConstant G = invariantFactorDavenportBound G := by
  rw [rank_eq_length_invariantFactors G] at hr
  rcases hEq : TauCeti.AddCommGroup.invariantFactors G with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, rest⟩⟩⟩
  · have hsub : Subsingleton G := TauCeti.AddCommGroup.invariantFactors_eq_nil_iff.mp hEq
    rw [davenportConstant_eq_one_iff.mpr hsub, invariantFactorDavenportBound_eq_one_iff.mpr hsub]
  · have hcyc : IsAddCyclic G := IsAddCyclic.of_exponent_eq_card <| by
      have h1 := TauCeti.AddCommGroup.prod_invariantFactors (A := G)
      have h2 := TauCeti.AddCommGroup.getLast_invariantFactors (A := G) (by simp [hEq])
      simp only [hEq, List.prod_cons, List.prod_nil, mul_one, List.getLast_singleton] at h1 h2
      exact h2.symm.trans h1
    rw [IsAddCyclic.davenportConstant_eq_card G,
      IsAddCyclic.invariantFactorDavenportBound_eq_card G]
  · obtain ⟨hpw, hgt, ⟨eG⟩⟩ := TauCeti.AddCommGroup.invariantFactors_eq_iff.mp hEq
    have hd₁ : 1 < d₁ := hgt d₁ (by simp)
    have hd₂ : 1 < d₂ := hgt d₂ (by simp)
    have hdvd : d₁ ∣ d₂ := (List.pairwise_cons.mp hpw).1 d₂ (by simp)
    have : NeZero d₁ := ⟨(Nat.zero_lt_of_lt hd₁).ne'⟩
    have : NeZero d₂ := ⟨(Nat.zero_lt_of_lt hd₂).ne'⟩
    rw [davenportConstant_congr (eG.trans (piTwoAddEquivProd d₁ d₂)),
      davenportConstant_zmod_prod_zmod_of_dvd (Nat.zero_lt_of_lt hd₁) (Nat.zero_lt_of_lt hd₂) hdvd,
      invariantFactorDavenportBound_def, hEq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  · simp [hEq] at hr

/-- Benchmark composite rank-$2$ evaluation:
$D(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}) = 7$. -/
@[simp]
theorem davenportConstant_zmod_two_prod_zmod_six :
    davenportConstant (ZMod 2 × ZMod 6) = 7 := by
  simpa using davenportConstant_zmod_prod_zmod_of_dvd (by decide : 0 < 2) (by decide : 0 < 6)
    (by decide : 2 ∣ 6)

end AddCommGroup

namespace CommGroup

private lemma rank_additive_le (G : Type*) [Group G] [Group.FG G] :
    AddGroup.rank (Additive G) ≤ Group.rank G := by
  classical
  obtain ⟨S, hScard, hScl⟩ := Group.rank_spec G
  let S' : Finset (Additive G) := S.map Additive.ofMul.toEmbedding
  have hpre : Additive.toMul ⁻¹' (S : Set G) = (S' : Set (Additive G)) := by ext x; simp [S']
  have hcl : AddSubgroup.closure (S' : Set (Additive G)) = ⊤ := by
    rw [← hpre, ← Subgroup.toAddSubgroup_closure, hScl, OrderIso.map_top]
  exact (AddGroup.rank_le hcl).trans (by simp [S', hScard])

/-- Multiplicative counterpart of the Olson–van Emde Boas–Kruyswijk theorem: for every finite
commutative group $G$ with $\mathrm{rk}(G) \le 2$, Davenport's constant equals the
invariant-factor bound: $D(G) = D^*(G)$. -/
theorem davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two
    {G : Type*} [CommGroup G] [Finite G] (hr : Group.rank G ≤ 2) :
    davenportConstant G = invariantFactorDavenportBound G := by
  have hr' : AddGroup.rank (Additive G) ≤ 2 := (rank_additive_le G).trans hr
  rw [davenportConstant_def, invariantFactorDavenportBound_def]
  exact AddCommGroup.davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two hr'

end CommGroup

end
