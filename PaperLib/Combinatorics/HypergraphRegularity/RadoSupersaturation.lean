module

public import PaperLib.Combinatorics.HypergraphRegularity.RadoDeuber
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Rado Supersaturation and Container Package

Proves `Matrix.radoHypergraph_robust_supersaturation` and `Matrix.radoHypergraph_container_package`.
-/

open Finset TauCeti.UniformHypergraph
open scoped BigOperators

namespace Matrix

public section

private abbrev rBox {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → ℕ) :=
  Fintype.piFinset fun k : ι ↦ Icc (L k) (2 * L k)

private lemma card_rBox {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → ℕ) :
    #(rBox L) = ∏ k, (L k + 1) := by
  rw [Fintype.card_piFinset]; exact prod_congr rfl fun k _ ↦ by rw [Nat.card_Icc]; omega

private lemma sum_ge {d : ℕ} (f : Fin d → ℤ) (r₀ : Fin d) (h0 : ∀ r < r₀, f r = 0) :
    ∑ r, f r = f r₀ + ∑ s ∈ univ.filter (r₀ < ·), f s := by
  rw [← add_sum_erase _ _ (mem_univ r₀)]
  congr 1
  exact (sum_subset (fun s hs ↦ mem_erase.mpr ⟨(mem_filter.mp hs).2.ne', mem_univ _⟩)
    fun s hs hns ↦ h0 s (lt_of_le_of_ne
      (not_lt.mp fun h ↦ hns (mem_filter.mpr ⟨mem_univ _, h⟩)) (mem_erase.mp hs).1)).symm

private lemma lacTail {M Q R t : ℕ} {L a : Fin M → ℕ} {c : Fin M → ℤ} {k : Fin M}
    (hs : ∀ {i j : Fin M}, i < j → Q * L j ≤ L i) (ha : ∀ i, a i ≤ 2 * L i)
    (hc0 : ∀ i ≤ k, c i = 0) (hcR : ∀ i, (c i).natAbs ≤ R)
    (hQ : t * (2 * M * R) < Q) (hL : 1 ≤ L k) :
    t * (∑ i, c i * (a i : ℤ)).natAbs < L k := by
  let s := univ.filter (k < ·)
  rw [(sum_subset (filter_subset _ _) fun i _ hi ↦ by
    rw [hc0 i (not_lt.mp fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩)), zero_mul]).symm]
  refine Nat.lt_of_mul_lt_mul_left (a := Q)
    (lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hQ hL))
  calc Q * (t * (∑ i ∈ s, c i * (a i : ℤ)).natAbs)
      ≤ ∑ i ∈ s, Q * (t * (R * (2 * L i))) := by
        rw [← mul_sum, ← mul_sum]; gcongr
        exact (natAbs_sum_le _ _).trans <| sum_le_sum fun i _ ↦ by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul (hcR i) (ha i)
    _ ≤ ∑ _i ∈ s, 2 * t * R * L k := sum_le_sum fun i hi ↦ by
        rw [show Q * (t * (R * (2 * L i))) = 2 * t * R * (Q * L i) by ring]
        gcongr; exact hs (mem_filter.mp hi).2
    _ ≤ t * (2 * M * R) * L k := by
        rw [sum_const, smul_eq_mul, show t * (2 * M * R) * L k = M * (2 * t * R * L k) by ring]
        gcongr; exact (card_le_univ _).trans_eq (card_fin M)

private lemma overcount {d n₀ M B N : ℕ} (u : Fin d → Fin n₀ → ℤ)
    (hu : LinearIndependent ℚ fun r j ↦ (u r j : ℚ))
    {L : Fin M → ℕ} (hLN : ∀ k, L k + 1 ≤ N)
    {G : Finset (Fin M → ℕ)} (hG : G ⊆ rBox L)
    {E : Finset (Finset ↥(Icc 1 N))} (hmc : ∀ e ∈ E, #e = n₀)
    (hW : ∀ a : G, ∃ (κ : Fin d → Fin M) (α : Fin M → ℕ)
      (β : Fin M → Fin M → ℤ) (x : Fin n₀ → ↥(Icc 1 N)),
      Function.Injective κ ∧ (∀ k, 1 ≤ α k ∧ α k ≤ B) ∧
      (∀ k j, j ≤ k → β k j = 0) ∧ (∀ k j, (β k j).natAbs ≤ B) ∧
      (∀ j, ((x j).val : ℤ) = ∑ r, u r j * ((α (κ r) : ℤ) * a.val (κ r) +
        ∑ i, β (κ r) i * (a.val i : ℤ))) ∧ univ.image x ∈ E) :
    #G ≤ #E * (M ^ d * (B + 1) ^ M * (2 * B + 1) ^ (M * M) * n₀ ^ n₀ * N ^ (M - d)) := by
  classical
  let C := M ^ d * (B + 1) ^ M * (2 * B + 1) ^ (M * M) * n₀ ^ n₀
  choose κ α β x hκi hα hβ0 hβb hx he using hW
  let Ω := (Fin d → Fin M) × (Fin M → Fin (B + 1)) ×
    (Fin M → Fin M → Icc (-(B : ℤ)) B) × (Σ e : E, Fin n₀ → e.val)
  have hΩ : Fintype.card Ω = #E * C := by
    have hm' (e : E) := hmc e.val e.property
    dsimp only [Ω, C]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_sigma,
      Fintype.card_coe, Int.card_Icc, hm', sum_const, card_univ, smul_eq_mul]
    rw [show ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 by omega, ← pow_mul]; ring
  let D (a : G) : Ω :=
    (κ a, fun k ↦ ⟨α a k, Nat.lt_succ_of_le (hα a k).2⟩,
     fun k j ↦ ⟨β a k j, mem_Icc.mpr (by have := hβb a k j; omega)⟩,
     ⟨⟨univ.image (x a), he a⟩,
      fun j ↦ ⟨x a j, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩⟩)
  have hf : ∀ y ∈ G.attach.image D, #(G.attach.filter fun a ↦ D a = y) ≤ N ^ (M - d) := by
    intro y hy
    let T := G.attach.filter fun a ↦ D a = y
    rcases mem_image.mp hy with ⟨a₀, _, rfl⟩
    let κ₀ := κ a₀
    let W : Finset (Fin M) := univ \ univ.image κ₀
    have hW : #W = M - d := by
      rw [card_sdiff_of_subset (subset_univ _), card_fin,
        card_image_of_injective _ (hκi a₀), card_fin]
    let π (a : G) (j : W) : ℕ := a.val j.val
    have hinj : Set.InjOn π (T : Set _) := by
      intro a₁ h1 a₂ h2 hπ
      have h10 := (mem_filter.mp h1).2; have h20 := (mem_filter.mp h2).2
      have h12 := h10.trans h20.symm
      have hκ1 : κ a₁ = κ₀ := congrArg (·.1) h10
      have hκ2 : κ a₂ = κ₀ := congrArg (·.1) h20
      have hαe k : α a₁ k = α a₂ k := congrArg Fin.val (congrFun (congrArg (·.2.1) h12) k)
      have hβe k j : β a₁ k j = β a₂ k j :=
        congrArg Subtype.val (congrFun (congrFun (congrArg (·.2.2.1) h12) k) j)
      have hxe j : (x a₁ j).val = (x a₂ j).val := congrArg (fun z : Ω ↦ (z.2.2.2.2 j).val.val) h12
      let g (a : G) k : ℤ := (α a₁ k : ℤ) * a.val k + ∑ i, β a₁ k i * (a.val i : ℤ)
      have hg r : g a₁ (κ₀ r) = g a₂ (κ₀ r) := by
        refine sub_eq_zero.mp (Int.cast_eq_zero.mp <| (Fintype.linearIndependent_iff.mp hu)
          (fun r ↦ ((g a₁ (κ₀ r) - g a₂ (κ₀ r) : ℤ) : ℚ)) ?_ r)
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have h1 := hx a₁ j; have h2 := hx a₂ j
        rw [hκ1] at h1; simp only [hκ2, ← hαe, ← hβe] at h2
        have h3 : ∑ r, (u r j : ℚ) * g a₁ (κ₀ r) =
            ∑ r, (u r j : ℚ) * g a₂ (κ₀ r) := by
          exact_mod_cast h1.symm.trans ((congrArg (Nat.cast : ℕ → ℤ) (hxe j)).trans h2)
        push_cast; simp_rw [sub_mul, mul_comm _ (u _ j : ℚ)]
        rw [sum_sub_distrib, h3, sub_self]
      have hd : ∀ m (j : Fin M), M - 1 - j.val = m → a₁.val j = a₂.val j := fun m ↦
        Nat.strongRecOn m fun m ih j hm ↦ by
          by_cases hj : j ∈ univ.image κ₀
          · rcases mem_image.mp hj with ⟨r, -, rfl⟩
            have hs : ∑ i, β a₁ (κ₀ r) i * (a₁.val i : ℤ) =
                ∑ i, β a₁ (κ₀ r) i * (a₂.val i : ℤ) :=
              sum_congr rfl fun i _ ↦ if hik : i ≤ κ₀ r then by
                rw [hβ0 a₁ _ _ hik, zero_mul, zero_mul]
              else by rw [ih (M - 1 - i.val) (by omega) i rfl]
            have h1 := hg r
            exact Nat.cast_inj.mp <| mul_left_cancel₀
              (by have := (hα a₁ (κ₀ r)).1; omega : (α a₁ (κ₀ r) : ℤ) ≠ 0)
              (by dsimp only [g] at h1; linarith)
          · exact congrFun hπ ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩
      exact Subtype.ext (funext fun j ↦ hd (M - 1 - j.val) j rfl)
    calc #T = #(T.image π) := (card_image_of_injOn hinj).symm
      _ ≤ ∏ j : W, (L j.val + 1) := (card_le_card fun y hy ↦ by
          rcases mem_image.mp hy with ⟨a, _, rfl⟩
          exact Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp (hG a.property) j.val
        ).trans_eq (card_rBox _)
      _ ≤ ∏ _j : W, N := prod_le_prod fun j _ ↦ hLN j.val
      _ = N ^ (M - d) := by rw [prod_const, card_univ, Fintype.card_coe, hW]
  calc #G = #G.attach := card_attach.symm
    _ ≤ N ^ (M - d) * #(G.attach.image D) := card_le_mul_card_image G.attach _ hf
    _ ≤ N ^ (M - d) * Fintype.card Ω := by gcongr; exact card_le_univ _
    _ = #E * (C * N ^ (M - d)) := by rw [hΩ]; ring

/-- Robust supersaturation for the `n₀`-uniform Rado hypergraph under `q`-colorings. -/
theorem radoHypergraph_robust_supersaturation {m₀ n₀ : ℕ}
    (A : Matrix (Fin m₀) (Fin n₀) ℤ)
    (hm : 1 ≤ m₀) (hmn : m₀ < n₀)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = m₀)
    (hpr : A.IsPartitionRegular)
    (hirred : ∀ i j : Fin n₀, i ≠ j →
      ∃ x : Fin n₀ → ℚ, (A.map (Int.cast : ℤ → ℚ)).mulVec x = 0 ∧ x i ≠ x j)
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ (δ c_sup : ℝ) (N₀ : ℕ), 0 < δ ∧ 0 < c_sup ∧ 1 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (U : Finset ↥(Icc 1 N)) (χ : ↥(Icc 1 N) → Fin q),
          (#(univ \ U) : ℝ) ≤ δ * (N : ℝ) →
          c_sup * (N : ℝ) ^ (n₀ - m₀) ≤
            (#(((radoHypergraph A N).induce U).edges.filter fun e ↦
              ∃ γ : Fin q, ∀ v ∈ e, χ v = γ) : ℝ) := by
  classical
  let d := n₀ - m₀
  obtain ⟨c₀, p₀, u, blk, hc₀, _, hsol, hli, hdg, hlt, hgt, hsep⟩ :=
    exists_deuber_kernel_basis A hmn hrank hpr hirred
  let Mu := max c₀ p₀; let M := q * (d - 1) + 1
  have hdM : d ≤ M := by
    have : 1 * (d - 1) ≤ q * (d - 1) := by gcongr
    omega
  obtain ⟨B, P, hB1, _, hD⟩ := exists_mono_deuber_levels (p := p₀) (q := q) hc₀ M
  let b := 2 * c₀ * P + 2
  let Q := 12 * Mu * M * B + 2 * (2 * M * B) + 2 * M * P + 1
  have hb1 : 1 ≤ b := by omega
  have hQ1 : 1 ≤ Q := by omega
  let K := lacunaryScale b Q
  have hK := lacunaryScale_pos hb1 hQ1
  let C := M ^ d * (B + 1) ^ M * (2 * B + 1) ^ (M * M) * n₀ ^ n₀
  have hC : 0 < C := by
    have : 0 < M := by omega
    have : 0 < n₀ := by omega
    positivity
  let Pat : Finset (Fin M × ℕ × (Fin M → ℤ)) :=
    ((univ : Finset (Fin M)) ×ˢ Icc 1 P ×ˢ
      Fintype.piFinset fun _ : Fin M ↦ Icc (-(P : ℤ)) P).filter
      fun p ↦ ∀ i ≤ p.1, p.2.2 i = 0
  let ev (a : Fin M → ℕ) (p : Fin M × ℕ × (Fin M → ℤ)) : ℤ :=
    (c₀ : ℤ) * p.2.1 * a p.1 + ∑ i, p.2.2 i * (a i : ℤ)
  let δ : ℝ := 1 / (2 * ((#Pat : ℝ) * K M + 1))
  let c_sup : ℝ := 1 / (2 * (C : ℝ) * (K M : ℝ) ^ M)
  have hKM : (0 : ℝ) < K M := Nat.cast_pos.mpr (hK M)
  refine ⟨δ, c_sup, K M, by positivity, by positivity, hK M, fun N hN U χ hU ↦ ?_⟩
  have hN1 : 1 ≤ N := (hK M).trans hN
  let L (k : Fin M) := N / K k.val
  have hL k : 1 ≤ L k := Nat.div_pos ((lacunaryScale_mono hQ1 k.isLt.le).trans hN) (hK k.val)
  have hbK k : b ≤ K k :=
    (lacunaryScale_zero b Q).symm.trans_le (lacunaryScale_mono hQ1 (Nat.zero_le _))
  have hLN k : L k + 1 ≤ N := by
    have := (Nat.mul_le_mul_right (L k) ((by omega : 2 ≤ b).trans (hbK k.val))).trans
      (Nat.mul_div_le N _)
    have := hL k; omega
  have hNK (k : Fin M) : N ≤ K M * (L k + 1) :=
    (Nat.lt_mul_div_succ N (hK k.val)).le.trans (by gcongr; exact lacunaryScale_mono hQ1 k.isLt.le)
  have hstep {k₁ k₂ : Fin M} (h : k₁ < k₂) : Q * L k₂ ≤ L k₁ := by
    have h1 := Nat.div_le_div_left (a := N) (lacunaryScale_step_le (base := b) hQ1 h)
      (Nat.mul_pos hQ1 (hK k₁.val))
    rw [mul_comm, ← Nat.div_div_eq_div_mul] at h1
    exact (Nat.mul_le_mul_left Q h1).trans (Nat.mul_div_le _ _)
  let Box := rBox L
  let G := Box.filter fun a ↦ ∀ p ∈ Pat, ∃ v ∈ U, (v.val : ℤ) = ev a p
  let E := ((radoHypergraph A N).induce U).edges.filter fun e ↦ ∃ γ, ∀ v ∈ e, χ v = γ
  have hGge : (1 / 2 : ℝ) * #Box ≤ #G := by
    let Bad := Box \ G
    let F p (v : ↥(Icc 1 N)) := Box.filter fun a ↦ ev a p = (v.val : ℤ)
    have hsub : Bad ⊆ Pat.biUnion fun p ↦ (univ \ U).biUnion (F p) := by
      intro a ha
      rcases mem_sdiff.mp ha with ⟨haB, hng⟩
      obtain ⟨p, hp, hbad⟩ : ∃ p ∈ Pat, ∀ v ∈ U, (v.val : ℤ) ≠ ev a p := by
        by_contra! h; exact hng (mem_filter.mpr ⟨haB, h⟩)
      rcases mem_filter.mp hp with ⟨hp', hp0⟩
      simp only [mem_product, mem_univ, true_and, mem_Icc, Fintype.mem_piFinset] at hp'
      rcases hp' with ⟨⟨h1, hP⟩, hμ⟩
      have ha' i := mem_Icc.mp (Fintype.mem_piFinset.mp haB i)
      have ht := lacTail (R := P) (t := 1) hstep (fun i ↦ (ha' i).2) hp0
        (fun i ↦ by have := hμ i; omega) (by omega) (hL p.1)
      have : (L p.1 : ℤ) ≤ (c₀ : ℤ) * p.2.1 * a p.1 := by
        exact_mod_cast (one_mul _).symm.trans_le
          (Nat.mul_le_mul (Nat.mul_le_mul hc₀ h1) (ha' p.1).1)
      have : (c₀ : ℤ) * p.2.1 * a p.1 + L p.1 ≤ N := by
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left c₀ hP) (ha' p.1).2
        have h3 := (Nat.mul_le_mul_right (L p.1)
          ((by omega : 2 * c₀ * P + 1 ≤ b).trans (hbK p.1.val))).trans (Nat.mul_div_le N _)
        exact_mod_cast (by linarith : c₀ * p.2.1 * a p.1 + L p.1 ≤ N)
      have hev : 1 ≤ ev a p ∧ ev a p ≤ (N : ℤ) := by dsimp only [ev]; omega
      let v : ↥(Icc 1 N) := ⟨(ev a p).toNat, mem_Icc.mpr (by omega)⟩
      have hv : (v.val : ℤ) = ev a p := by dsimp only [v]; omega
      exact mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨v,
        mem_sdiff.mpr ⟨mem_univ _, fun h ↦ hbad v h hv⟩,
        mem_filter.mpr ⟨haB, hv.symm⟩⟩⟩
    have hfib : ∀ p ∈ Pat, ∀ v : ↥(Icc 1 N), (L p.1 + 1) * #(F p v) ≤ #Box := by
      intro p hp v
      rcases mem_filter.mp hp with ⟨hp, hp0⟩
      have hμ1 : 1 ≤ p.2.1 := (mem_Icc.mp (mem_product.mp (mem_product.mp hp).2).1).1
      let S : Finset (Fin M) := univ.erase p.1
      have hinj : Set.InjOn (fun (a : Fin M → ℕ) (i : S) ↦ a i.val) (F p v : Set _) := by
        intro a₁ h1 a₂ h2 hπ
        have ho i (hi : i ≠ p.1) : a₁ i = a₂ i :=
          congrFun hπ ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩⟩
        have hs : ∑ i, p.2.2 i * (a₁ i : ℤ) = ∑ i, p.2.2 i * (a₂ i : ℤ) :=
          sum_congr rfl fun i _ ↦ if hi : i = p.1 then by
            rw [hi, hp0 _ le_rfl, zero_mul, zero_mul] else by rw [ho i hi]
        have ha1 := (mem_filter.mp h1).2; have ha2 := (mem_filter.mp h2).2
        ext i; by_cases hi : i = p.1
        · rw [hi]; exact Nat.cast_inj.mp <| mul_left_cancel₀
            (by positivity : (c₀ : ℤ) * p.2.1 ≠ 0)
            (by dsimp only [ev] at ha1 ha2; linarith)
        · exact ho i hi
      exact (Nat.mul_le_mul_left _ <| (card_image_of_injOn hinj).symm.trans_le <|
        (card_le_card fun y hy ↦ by
          rcases mem_image.mp hy with ⟨a, ha, rfl⟩
          exact Fintype.mem_piFinset.mpr fun i ↦
            Fintype.mem_piFinset.mp (mem_filter.mp ha).1 i.val).trans_eq
        ((card_rBox (fun i : S ↦ L i.val)).trans (prod_coe_sort S fun i ↦ L i + 1))).trans_eq
        ((mul_prod_erase univ (fun i ↦ L i + 1) (mem_univ p.1)).trans (card_rBox L).symm)
    have hBad : N * #Bad ≤ #Pat * #(univ \ U) * (K M * #Box) := by
      calc N * #Bad ≤ ∑ p ∈ Pat, ∑ v ∈ univ \ U, N * #(F p v) := by
            simp only [← mul_sum]; gcongr
            exact (card_le_card hsub).trans
              (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
        _ ≤ ∑ _p ∈ Pat, ∑ _v ∈ univ \ U, K M * #Box :=
            sum_le_sum fun p hp ↦ sum_le_sum fun v _ ↦
              (Nat.mul_le_mul_right _ (hNK p.1)).trans
                ((mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ (hfib p hp v)))
        _ = #Pat * #(univ \ U) * (K M * #Box) := by simp [mul_assoc]
    have hBR : (N : ℝ) * #Bad ≤ (#Pat : ℝ) * #(univ \ U) * (K M * #Box) := by
      exact_mod_cast hBad
    have hpart : (#Bad : ℝ) + #G = #Box := by
      exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _)
    have h2 : 2 * ((#Pat : ℝ) * K M * #(univ \ U)) ≤ N := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hU
      have : (0 : ℝ) ≤ #(univ \ U) := Nat.cast_nonneg _; linarith
    have := le_of_mul_le_mul_left (a := (N : ℝ))
      (by have := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg #Box); linarith :
        (N : ℝ) * (2 * #Bad) ≤ N * #Box) (Nat.cast_pos.mpr hN1)
    linarith
  have hu r j : (u r j).natAbs ≤ Mu := by
    rcases lt_trichotomy r (blk j) with h | rfl | h
    · simp [hlt j r h]
    · rw [hdg j, Int.natAbs_natCast]; exact le_max_left _ _
    · exact (hgt j r h).trans (le_max_right _ _)
  let χZ (z : ℤ) : Fin q :=
    if h : ∃ v : ↥(Icc 1 N), (v.val : ℤ) = z then χ h.choose else ⟨0, hq⟩
  have hχZ (v : ↥(Icc 1 N)) : χZ (v.val : ℤ) = χ v := by
    have h : ∃ w : ↥(Icc 1 N), (w.val : ℤ) = v.val := ⟨v, rfl⟩
    simp only [χZ, h, ↓reduceDIte]
    exact congrArg χ (Subtype.ext (Int.ofNat.inj h.choose_spec))
  have hGle : #G ≤ #E * (C * N ^ (M - d)) :=
    overcount u hli hLN (filter_subset _ _)
      (fun e he ↦ ((mem_radoHypergraph_edges A N).mp
        (mem_induce_edges_iff.mp (mem_filter.mp he).1).1).1) fun ⟨a, ha⟩ ↦ by
    rcases mem_filter.mp ha with ⟨haB, haU⟩
    have ha' i := mem_Icc.mp (Fintype.mem_piFinset.mp haB i)
    obtain ⟨α, β, γ, hα, hβ0, hβb, hDe⟩ := hD (fun k ↦ (a k : ℤ)) χZ
    obtain ⟨c0, hc0'⟩ : ∃ c0, d ≤ #(univ.filter fun k : Fin M ↦ γ k = c0) := by
      by_contra! h
      have h1 := card_eq_sum_card_fiberwise (f := γ) (s := univ) (t := univ) fun _ _ ↦ mem_univ _
      have h2 := sum_le_sum fun c (_ : c ∈ univ) ↦ Nat.le_sub_one_of_lt (h c)
      simp only [card_fin, sum_const, smul_eq_mul] at h1 h2; omega
    let S := univ.filter fun k : Fin M ↦ γ k = c0
    let κ : Fin d ↪o Fin M := (Fin.castLEOrderEmb hc0').trans (S.orderEmbOfFin rfl)
    have hκc r : γ (κ r) = c0 :=
      (mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨r.val, r.isLt.trans_le hc0'⟩)).2
    let g (k : Fin M) : ℤ := (α k : ℤ) * a k + ∑ i, β k i * (a i : ℤ)
    let h (r : Fin d) : ℤ := g (κ r)
    have hg k : (L k : ℤ) < 2 * g k ∧ g k ≤ 3 * (B : ℤ) * L k := by
      have ht := lacTail (t := 2) hstep (fun i ↦ (ha' i).2) (hβ0 k) (hβb k) (by omega) (hL k)
      have : (L k : ℤ) ≤ α k * a k := by
        exact_mod_cast (one_mul _).symm.trans_le (Nat.mul_le_mul (hα k).1 (ha' k).1)
      have : (α k : ℤ) * a k ≤ 2 * B * L k := by
        exact_mod_cast (Nat.mul_le_mul (hα k).2 (ha' k).2).trans_eq (by ring)
      have : (L k : ℤ) ≤ B * L k := by
        exact_mod_cast (one_mul _).symm.trans_le (Nat.mul_le_mul_right _ hB1)
      have : -(L k : ℤ) < 2 * ∑ i, β k i * (a i : ℤ) ∧
          2 * ∑ i, β k i * (a i : ℤ) < L k := by omega
      exact ⟨by dsimp only [g]; linarith, by dsimp only [g]; linarith⟩
    have hh0 r : 0 < h r := by
      have := (hg (κ r)).1; have : (1 : ℤ) ≤ L (κ r) := by exact_mod_cast hL (κ r)
      dsimp only [h]; linarith
    have hhl r : 2 * (Mu : ℤ) * ∑ s ∈ univ.filter (r < ·), h s < h r := by
      let F := univ.filter (r < ·)
      have hs : ∑ s ∈ F, h s ≤ 3 * (B : ℤ) * ∑ s ∈ F, (L (κ s) : ℤ) :=
        (sum_le_sum fun s _ ↦ (hg (κ s)).2).trans_eq (mul_sum _ _ _).symm
      have hst : (Q : ℤ) * ∑ s ∈ F, (L (κ s) : ℤ) ≤ M * L (κ r) := by
        rw [mul_sum]
        refine (sum_le_sum fun s hs ↦ show (Q : ℤ) * L (κ s) ≤ L (κ r) by
          exact_mod_cast hstep (κ.lt_iff_lt.mpr (mem_filter.mp hs).2)).trans ?_
        rw [sum_const, nsmul_eq_mul]; gcongr
        exact_mod_cast ((card_le_univ _).trans_eq (card_fin d)).trans hdM
      have := mul_le_mul_of_nonneg_left hst (by positivity : (0 : ℤ) ≤ 12 * Mu * B)
      have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℤ) ≤ 4 * Q * Mu)
      have := mul_lt_mul_of_pos_right
        (by exact_mod_cast (by omega : 12 * Mu * M * B < Q) : (12 * Mu * M * B : ℤ) < Q)
        (by exact_mod_cast hL (κ r) : (0 : ℤ) < L (κ r))
      have := mul_lt_mul_of_pos_left (hg (κ r)).1 (by exact_mod_cast hQ1 : (0 : ℤ) < Q)
      exact lt_of_mul_lt_mul_left (by dsimp only [h] at *; linarith :
        (2 * (Q : ℤ)) * (2 * Mu * ∑ s ∈ F, h s) < 2 * Q * h r) (by positivity)
    let xZ (j : Fin n₀) : ℤ := ∑ r, u r j * h r
    have hxP j : ∃ v, v ∈ U ∧ (v.val : ℤ) = xZ j ∧ χ v = c0 := by
      let f (t : Fin M) : ℤ := if ht : ∃ r, blk j < r ∧ κ r = t then u ht.choose j else 0
      have hf0 t (ht : t ≤ κ (blk j)) : f t = 0 := by
        dsimp only [f]; split_ifs with hex
        · rcases hex with ⟨r, hr, rfl⟩; exact absurd (κ.lt_iff_lt.mpr hr) (not_lt.mpr ht)
        · rfl
      have hfb t : (f t).natAbs ≤ p₀ := by
        dsimp only [f]; split_ifs with hex
        · exact hgt j hex.choose hex.choose_spec.1
        · simp
      have hxe : xZ j = c₀ * g (κ (blk j)) + ∑ t, f t * g t := by
        have h1 : ∑ t, f t * g t = ∑ r ∈ univ.filter (blk j < ·), u r j * h r := by
          rw [← sum_subset (subset_univ ((univ.filter (blk j < ·)).image κ)) fun t _ ht ↦ by
            have hn : ¬ ∃ r, blk j < r ∧ κ r = t := fun ⟨r, hr, hrt⟩ ↦
              ht (mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩, hrt⟩)
            simp only [f, hn, ↓reduceDIte, zero_mul],
            sum_image fun _ _ _ _ he ↦ κ.injective he]
          refine sum_congr rfl fun r hr ↦ ?_
          have hex : ∃ r', blk j < r' ∧ κ r' = κ r := ⟨r, (mem_filter.mp hr).2, rfl⟩
          simp only [f, hex, ↓reduceDIte, κ.injective hex.choose_spec.2, h]
        rw [h1, ← hdg j]
        exact sum_ge (fun r ↦ u r j * h r) (blk j) fun r hr ↦ by rw [hlt j r hr, zero_mul]
      obtain ⟨hcol, μ₀, μ, hμ1, hμP, hμ0, hμb, hv⟩ := hDe (κ (blk j)) f hf0 hfb
      rw [← hxe] at hcol hv
      obtain ⟨v, hvU, hvv⟩ := haU (κ (blk j), μ₀, μ) <| mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_Icc.mpr ⟨hμ1, hμP⟩,
          Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr
            (by dsimp only; have := hμb i; omega)⟩⟩, hμ0⟩
      have hvx : (v.val : ℤ) = xZ j := hvv.trans hv.symm
      exact ⟨v, hvU, hvx, (hχZ v).symm.trans (hvx ▸ hcol.trans (hκc (blk j)))⟩
    choose x hx using hxP
    have hxv j := (hx j).2.1
    have hxs : A.mulVec (fun j ↦ ((x j).val : ℤ)) = 0 := by
      ext i
      simp only [mulVec, dotProduct, Pi.zero_apply, hxv, xZ, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun r _ ↦ ?_
      have h0 : ∑ j, A i j * u r j = 0 := by simpa [mulVec, dotProduct] using congrFun (hsol r) i
      simp_rw [← mul_assoc]; rw [← sum_mul, h0, zero_mul]
    have hxi : Function.Injective x := by
      intro i j hij; by_contra hne
      have hxeq : xZ i = xZ j := by rw [← hxv i, ← hxv j, hij]
      let Sd := univ.filter fun r ↦ u r i ≠ u r j
      have hne' : Sd.Nonempty :=
        let ⟨r, hr⟩ := hsep i j hne; ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
      let r₀ := Sd.min' hne'
      have hr0 : u r₀ i ≠ u r₀ j := (mem_filter.mp (min'_mem Sd hne')).2
      have hd0 : (u r₀ i - u r₀ j) * h r₀ +
          ∑ s ∈ univ.filter (r₀ < ·), (u s i - u s j) * h s = 0 :=
        (sum_ge (fun r ↦ (u r i - u r j) * h r) r₀ fun r hr ↦ by
          have : u r i = u r j := by_contra fun h ↦
            not_le.mpr hr (min'_le Sd r (mem_filter.mpr ⟨mem_univ _, h⟩))
          rw [this, sub_self, zero_mul]).symm.trans
          (by simpa [xZ, sub_mul, sum_sub_distrib] using sub_eq_zero.mpr hxeq)
      have htl : |∑ s ∈ univ.filter (r₀ < ·), (u s i - u s j) * h s| < h r₀ :=
        (abs_sum_le_sum_abs _ _).trans_lt <| (sum_le_sum fun s _ ↦ by
          rw [abs_mul, abs_of_pos (hh0 s)]
          exact mul_le_mul_of_nonneg_right
            (abs_le.mpr (by have := hu s i; have := hu s j; omega)) (hh0 s).le).trans_lt <|
          (mul_sum _ _ _).symm.trans_lt (hhl r₀)
      have hlg : h r₀ ≤ |(u r₀ i - u r₀ j) * h r₀| := by
        rw [abs_mul, abs_of_pos (hh0 r₀)]; have := (hh0 r₀).le
        exact (one_mul _).symm.trans_le (by gcongr; rw [le_abs]; omega)
      rw [eq_neg_of_add_eq_zero_left hd0, abs_neg] at hlg; linarith
    refine ⟨κ, α, β, x, κ.injective, hα, hβ0, hβb, hxv,
      mem_filter.mpr ⟨mem_induce_edges_iff.mpr ⟨(mem_radoHypergraph_edges A N).mpr
        ⟨by rw [card_image_of_injective _ hxi, card_fin], x, hxi, rfl, hxs⟩,
        fun v hv ↦ let ⟨j, _, h⟩ := mem_image.mp hv; h ▸ (hx j).1⟩,
       c0, fun v hv ↦ let ⟨j, _, h⟩ := mem_image.mp hv; h ▸ (hx j).2.2⟩⟩
  have hBge : ((N : ℝ) / K M) ^ M ≤ #Box := by
    rw [card_rBox, Nat.cast_prod]
    exact (by rw [prod_const, card_fin] :
      ((N : ℝ) / K M) ^ M = ∏ _k : Fin M, ((N : ℝ) / K M)).trans_le <|
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
        rw [div_le_iff₀ hKM, mul_comm]; exact_mod_cast hNK k
  have : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  refine le_of_mul_le_mul_right (a := (C : ℝ) * (N : ℝ) ^ (M - d)) ?_ (by positivity)
  calc (c_sup * (N : ℝ) ^ d) * (C * (N : ℝ) ^ (M - d))
      = (1 / 2 : ℝ) * ((N : ℝ) / K M) ^ M := by
        rw [div_pow, show (N : ℝ) ^ M = (N : ℝ) ^ d * (N : ℝ) ^ (M - d) by
          rw [← pow_add, Nat.add_sub_of_le hdM]]
        dsimp only [c_sup]
        have : (C : ℝ) ≠ 0 := by positivity
        have : (K M : ℝ) ^ M ≠ 0 := by positivity
        field_simp
    _ ≤ (1 / 2 : ℝ) * #Box := by gcongr
    _ ≤ (#E : ℝ) * (C * (N : ℝ) ^ (M - d)) := hGge.trans (by exact_mod_cast hGle)

/-- Container package for `radoHypergraph`: nonemptiness, codegree, and omission. -/
theorem radoHypergraph_container_package {m₀ n₀ : ℕ}
    (A : Matrix (Fin m₀) (Fin n₀) ℤ)
    (hm : 1 ≤ m₀) (hmn : m₀ < n₀)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = m₀)
    (hpr : A.IsPartitionRegular)
    (hirred : ∀ i j : Fin n₀, i ≠ j →
      ∃ x : Fin n₀ → ℚ, (A.map (Int.cast : ℤ → ℚ)).mulVec x = 0 ∧ x i ≠ x j)
    {q : ℕ} (hq : 1 ≤ q) :
    let AQ := A.map (Int.cast : ℤ → ℚ)
    let m1 : ℝ := sSup ((fun W : Finset (Fin n₀) ↦
      ((#W : ℝ) - 1) / ((#W : ℝ) - 1 -
        ((AQ.rank : ℝ) -
          ((AQ.submatrix id fun j : {j : Fin n₀ // j ∉ W} ↦ j.val).rank : ℝ)))) ''
      {W : Finset (Fin n₀) | 2 ≤ #W ∧ AQ.rank + 1 <
        #W + (AQ.submatrix id fun j : {j : Fin n₀ // j ∉ W} ↦ j.val).rank})
    ∃ (K ε δ : ℝ) (N₀ : ℕ), 0 < K ∧ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        (radoHypergraph A N).edges.Nonempty ∧
        (radoHypergraph A N).IsCodegreeBounded K ((N : ℝ) ^ (-(1 / m1))) ∧
        ∀ C : Fin q → Finset ↥(Icc 1 N),
          (∀ c : Fin q,
            (#((radoHypergraph A N).induce (C c)).edges : ℝ) ≤
              ε * (#(radoHypergraph A N).edges : ℝ)) →
          δ * (N : ℝ) ≤ (#((univ : Finset ↥(Icc 1 N)) \ univ.biUnion C) : ℝ) := by
  classical
  intro AQ m1
  let d := n₀ - m₀
  obtain ⟨_, _, _, hm1⟩ := oneDensity_properties_of_irredundant A hm hmn hrank hpr hirred
  obtain ⟨δ, cs, N₀, hδ, hcs, hN₀, hsup⟩ :=
    radoHypergraph_robust_supersaturation A hm hmn hrank hpr hirred hq
  let K : ℝ := (n₀ : ℝ) ^ n₀ / cs
  let ε : ℝ := min (1 / 2) (cs / (2 * q))
  have hn0 : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine ⟨K, ε, δ, N₀, by positivity, lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), hδ, hN₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀.trans hN
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let H := radoHypergraph A N
  have hEge : cs * (N : ℝ) ^ d ≤ #H.edges :=
    (hsup N hN univ (fun _ ↦ ⟨0, hq⟩) (by
      simp only [sdiff_self, bot_eq_empty, card_empty, Nat.cast_zero]; positivity)).trans (by
      exact_mod_cast card_le_card fun e he ↦ (mem_induce_edges_iff.mp (mem_filter.mp he).1).1)
  refine ⟨card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hEge)), ?_, ?_⟩
  · rw [isCodegreeBounded_iff]
    intro ℓ hℓ1 hℓn T hT
    rw [Fintype.card_coe, Nat.card_Icc, add_tsub_cancel_right, codegree_def]
    let p : ℝ := (N : ℝ) ^ (-(1 / m1))
    let ET := H.edges.filter (T ⊆ ·)
    let J := (univ : Finset (T → Fin n₀)).filter Function.Injective
    have hJ : #J ≤ n₀ ^ n₀ := (card_filter_le _ _).trans <| by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hT]; gcongr
    have hex (e : ET) : ∃ (x : Fin n₀ → ↥(Icc 1 N)) (φ : T → Fin n₀),
        univ.image x = e.val ∧ A.mulVec (fun j ↦ ((x j).val : ℤ)) = 0 ∧
        Function.Injective φ ∧ ∀ v : T, x (φ v) = v.val := by
      obtain ⟨_, x, -, him, hsol⟩ := (mem_radoHypergraph_edges A N).mp (mem_filter.mp e.property).1
      have hp (v : T) : ∃ j, x j = v.val :=
        let ⟨j, _, hj⟩ := mem_image.mp (him.symm ▸ (mem_filter.mp e.property).2 v.property); ⟨j, hj⟩
      choose φ hφ using hp
      exact ⟨x, φ, him, hsol,
        fun _ _ h ↦ Subtype.ext ((hφ _).symm.trans (h ▸ hφ _)), hφ⟩
    choose x φ him hsol hφi hxv using hex
    have hfib : ∀ f ∈ J,
        (#(ET.attach.filter fun e ↦ φ e = f) : ℝ) * N ≤ p ^ (ℓ - 1) * (N : ℝ) ^ d := by
      intro f hf
      let W : Finset (Fin n₀) := univ.image f
      have hW : #W = ℓ := by
        rw [card_image_of_injective _ (mem_filter.mp hf).2, card_univ, Fintype.card_coe, hT]
      let val (j : W) : ℕ := ((mem_image.mp j.property).choose : ↥(Icc 1 N)).val
      let S := ET.attach.filter fun e ↦ φ e = f
      let g (e : ET) (j : Fin n₀) : ℕ := (x e j).val
      set rW := (AQ.submatrix id fun j : {j : Fin n₀ // j ∉ W} ↦ j.val).rank
      set dW := #W + rW - m₀
      have hSc : #S ≤ N ^ (d - dW) :=
        ((card_image_of_injOn (f := g) fun e₁ _ e₂ _ h ↦
          Subtype.ext <| (him e₁).symm.trans <|
            (funext fun j ↦ Subtype.ext (congrFun h j) : x e₁ = x e₂) ▸
              him e₂).symm.trans_le <| card_le_card fun y hy ↦ by
            rcases mem_image.mp hy with ⟨e, he, rfl⟩
            refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ (x e j).property,
              hsol e, fun j ↦ ?_⟩
            have hfe : φ e = f := (mem_filter.mp he).2
            have hv := (mem_image.mp j.property).choose_spec.2
            exact (congrArg (fun k ↦ (x e k).val) hv.symm).trans
              (congrArg Subtype.val (hfe ▸ hxv e (mem_image.mp j.property).choose))).trans
          (coord_fiber_card_le A hrank W N val)
      have hS : (#S : ℝ) * N ≤ (N : ℝ) ^ (d - dW) * N := by gcongr; exact_mod_cast hSc
      have hdW : dW ≤ d := by
        have := Matrix.rank_le_card_width
          (AQ.submatrix id fun j : {j : Fin n₀ // j ∉ W} ↦ j.val)
        have : Fintype.card {j : Fin n₀ // j ∉ W} = n₀ - #W := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        have : #W ≤ n₀ := (card_le_univ W).trans_eq (card_fin n₀)
        omega
      rcases eq_or_lt_of_le hℓ1 with rfl | hℓ2
      · obtain ⟨i₀, hW1⟩ := card_eq_one.mp hW
        have : 1 ≤ dW := by
          dsimp only [dW, rW, AQ]; rw [hW1, card_singleton]
          exact one_le_projDim_singleton A hrank hpr i₀
        simpa using hS.trans (by
          rw [← pow_succ]; exact pow_le_pow_right₀ (by exact_mod_cast hN1) (by omega))
      · have hb : ((#W : ℝ) - 1) / m1 ≤ (dW : ℝ) - 1 := hm1 W (by omega)
        rw [hW] at hb
        have hL : (N : ℝ) ^ (d - dW) * N = (N : ℝ) ^ (((d - dW : ℕ) : ℝ) + 1) := by
          rw [Real.rpow_add hNR, Real.rpow_natCast, Real.rpow_one]
        have hR : p ^ (ℓ - 1) * (N : ℝ) ^ d =
            (N : ℝ) ^ ((d : ℝ) - ((ℓ : ℝ) - 1) / m1) := by
          dsimp only [p]
          rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hNR.le, ← Real.rpow_natCast _ d,
            ← Real.rpow_add hNR, Nat.cast_sub hℓ1, Nat.cast_one]
          congr 1; ring
        refine hS.trans (hL ▸ hR ▸
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ?_)
        rw [Nat.cast_sub hdW]; linarith
    calc (#ET : ℝ) * N = ∑ f ∈ J, (#(ET.attach.filter fun e ↦ φ e = f) : ℝ) * N := by
          rw [← card_attach, card_eq_sum_card_fiberwise (f := φ) (t := J)
            fun e _ ↦ mem_filter.mpr ⟨mem_univ _, hφi e⟩, Nat.cast_sum, sum_mul]
      _ ≤ (#J : ℝ) * (p ^ (ℓ - 1) * (N : ℝ) ^ d) :=
          (sum_le_sum hfib).trans_eq (by rw [sum_const, nsmul_eq_mul])
      _ ≤ (n₀ : ℝ) ^ n₀ * (p ^ (ℓ - 1) * (N : ℝ) ^ d) := by gcongr; exact_mod_cast hJ
      _ = K * p ^ (ℓ - 1) * (cs * (N : ℝ) ^ d) := by dsimp only [K]; field_simp [hcs.ne']
      _ ≤ K * p ^ (ℓ - 1) * #H.edges := by gcongr
  · intro C hCs
    by_contra! hlt
    let U := univ.biUnion C
    let χ (v : ↥(Icc 1 N)) : Fin q := if hv : ∃ c, v ∈ C c then hv.choose else ⟨0, hq⟩
    let M := (H.induce U).edges.filter fun e ↦ ∃ γ, ∀ v ∈ e, χ v = γ
    have hsum : (#M : ℝ) ≤ q * (ε * #H.edges) := by
      have h1 : #M ≤ ∑ c : Fin q, #(H.induce (C c)).edges := (card_le_card fun e he ↦ by
        rcases mem_filter.mp he with ⟨heU, γ, hγ⟩
        rcases mem_induce_edges_iff.mp heU with ⟨heH, hU⟩
        refine mem_biUnion.mpr ⟨γ, mem_univ _, mem_induce_edges_iff.mpr
          ⟨heH, fun v hv ↦ ?_⟩⟩
        have h2 : ∃ c, v ∈ C c := let ⟨c, _, hc⟩ := mem_biUnion.mp (hU hv); ⟨c, hc⟩
        exact ((show χ v = h2.choose by simp only [χ, h2, ↓reduceDIte]).symm.trans
          (hγ v hv)) ▸ h2.choose_spec).trans card_biUnion_le
      exact (by exact_mod_cast h1 : (#M : ℝ) ≤ ∑ c, (#(H.induce (C c)).edges : ℝ)).trans
        ((sum_le_sum fun c _ ↦ hCs c).trans_eq (by simp [H]))
    have hle : (#H.edges : ℝ) ≤ (N : ℝ) ^ d := by
      exact_mod_cast card_radoHypergraph_edges_le A hrank N
    have hqε : (q : ℝ) * ε ≤ cs / 2 := calc
      (q : ℝ) * ε ≤ q * (cs / (2 * q)) := by gcongr; exact min_le_right _ _
      _ = cs / 2 := by field_simp
    have hge : cs * (N : ℝ) ^ d ≤ #M := hsup N hN U χ hlt.le
    have : (0 : ℝ) < cs * (N : ℝ) ^ d := by positivity
    have : (q : ℝ) * ε * #H.edges ≤ cs / 2 * (N : ℝ) ^ d := by gcongr
    linarith

end

end Matrix
