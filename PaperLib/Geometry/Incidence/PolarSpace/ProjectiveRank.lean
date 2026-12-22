module

public import PaperLib.Geometry.Incidence.PolarSpace.Defs
public import Mathlib.Order.Height
public import Mathlib.Order.JordanHolder

/-!
# Projective Polar Spaces of Finite Rank, Modular Rank, and Projection Symmetry

Bounded-rank projective polar spaces (`PolarSpace.IsProjectivePolarSpace P L n`), chain-height
projective rank `PolarSpace.SingularSubspace.rank` (`⊥` has rank `0`, points have rank `1`,
lines have rank `2`, maximal singular subspaces have rank `n`), Jordan–Hölder invariance of
composition-series lengths inside `PolarSpace.SingularSubspace.Sub M`, Grassmann modularity
$\mathrm{rk}(X \vee Y) + \mathrm{rk}(X \cap Y) = \mathrm{rk}(X) + \mathrm{rk}(Y)$, hyperplane
intersection $X \cap p^\perp \lessdot X$, codimension and projection rank symmetry
$\mathrm{rk}(X^Y) = \mathrm{rk}(Y^X)$, uniform maximal rank $n$, and $M^\perp = M$ for maximal
singular subspaces.

## Main declarations

- `PolarSpace.IsProjectivePolarSpace`: polar spaces with singular Veblen–Young projectivity and
  finite chain-length rank $n$.
- `PolarSpace.SingularSubspace.rank`, `PolarSpace.SingularSubspace.rank_le`,
  `PolarSpace.SingularSubspace.two_le_rank`, `PolarSpace.SingularSubspace.rank_bot`,
  `PolarSpace.SingularSubspace.rank_pointSubspace`,
  `PolarSpace.SingularSubspace.rank_lineSubspace`: chain-height rank and basic rank
  characterizations.
- `PolarSpace.SingularSubspace.Sub.instWellFoundedLT`,
  `PolarSpace.SingularSubspace.Sub.instWellFoundedGT`,
  `PolarSpace.SingularSubspace.exists_compositionSeries_Icc`,
  `PolarSpace.SingularSubspace.length_compositionSeries_eq`,
  `PolarSpace.SingularSubspace.rank_succ_of_covBy`: well-foundedness and Jordan–Hölder length
  invariance on `[⊥, M]`.
- `PolarSpace.SingularSubspace.rank_supOfIsPerp_add_rank_inf_eq`,
  `PolarSpace.SingularSubspace.covBy_infSetPerp_pointSubspace`,
  `PolarSpace.SingularSubspace.rank_sub_rank_infSetPerp_eq`,
  `PolarSpace.SingularSubspace.rank_projSubspace_comm`: Grassmann modularity, hyperplane
  collinearity, and projection rank symmetry $\mathrm{rk}(X^Y) = \mathrm{rk}(Y^X)$.
- `PolarSpace.SingularSubspace.isMax_iff_rank_eq`, `PolarSpace.SingularSubspace.exists_le_isMax`,
  `PolarSpace.SingularSubspace.setPerp_max_eq`: uniform maximal rank $n$ and $M^\perp = M$.

## References

* Antonio Pasini, *Computations regarding certain graphs associated to finite polar spaces*,
  arXiv:2105.12616 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PolarSpace

open Configuration

section ProjectiveRank

/-- A *projective polar space of finite rank `n`* is a polar space with singular Veblen–Young
projectivity whose strictly ascending chains of singular subspaces have bounded length at most `n`
and attain length `n`. -/
class IsProjectivePolarSpace (P L : Type*) [Membership P L] (n : outParam ℕ) : Prop extends
    IsPolarSpace P L, HasSingularVeblenYoung P L where
  /-- Every strictly ascending chain of singular subspaces has length at most `n`. -/
  chain_length_le : ∀ c : LTSeries (SingularSubspace P L), c.length ≤ n
  /-- There exists a strictly ascending chain of singular subspaces of length `n`. -/
  exists_chain_length : ∃ c : LTSeries (SingularSubspace P L), c.length = n

namespace SingularSubspace

/-- Projective rank (vector-space dimension) of a singular subspace `X`, defined as
`((Set.Iic X).chainHeight (· < ·)).toNat - 1`, so `⊥` has rank `0`, points have rank `1`,
lines have rank `2`, and maximal singular subspaces in rank `n` have rank `n`. -/
noncomputable def rank {P L : Type*} [Membership P L] (X : SingularSubspace P L) : ℕ :=
  ((Set.Iic X).chainHeight (· < ·)).toNat - 1

private lemma exists_finset_greatest {α : Type*} [PartialOrder α] (s : Finset α) :
    s.Nonempty → (s : Set α).Pairwise (fun a b ↦ a < b ∨ b < a) →
      ∃ m ∈ s, ∀ x ∈ s, x ≠ m → x < m := by
  classical
  induction s using Finset.induction_on with
  | empty => rintro ⟨_, hx⟩; exact absurd hx (Finset.notMem_empty _)
  | @insert a t hat ih =>
    intro _ hpair
    by_cases ht : t.Nonempty
    · have hpair_t : (t : Set α).Pairwise (fun x y ↦ x < y ∨ y < x) :=
        hpair.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
      obtain ⟨m, hm, hmax⟩ := ih ht hpair_t
      have ham : a ≠ m := fun h ↦ hat (h ▸ hm)
      rcases hpair (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hm) ham with
          hlt | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact hlt
        · exact hmax x hxt hxm
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx hxa ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact absurd rfl hxa
        · by_cases hxm : x = m
          · exact hxm ▸ hgt
          · exact (hmax x hxt hxm).trans hgt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, Finset.mem_insert_self a ∅, fun x hx hxa ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact absurd rfl hxa
      · exact absurd hx' (Finset.notMem_empty _)

private lemma exists_ltFun_of_isChain_finset {α : Type*} [PartialOrder α] :
    ∀ (k : ℕ) (s : Finset α), s.card = k + 1 →
      (s : Set α).Pairwise (fun a b ↦ a < b ∨ b < a) →
      ∃ f : Fin (k + 1) → α, (∀ i : Fin k, f i.castSucc < f i.succ) ∧ ∀ i, f i ∈ s
  | 0, s, hcard, _ => by
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨fun _ ↦ a, nofun, fun _ ↦ Finset.mem_singleton_self a⟩
  | k + 1, s, hcard, hpair => by
    classical
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmax⟩ := exists_finset_greatest s hsne hpair
    let s' := s.erase m
    have hcard' : s'.card = k + 1 := by
      have h1 := Finset.card_erase_of_mem hm
      change (s.erase m).card = k + 1
      omega
    have hpair' : (s' : Set α).Pairwise (fun a b ↦ a < b ∨ b < a) :=
      hpair.mono (Finset.coe_subset.mpr (Finset.erase_subset m s))
    obtain ⟨f, hf_step, hf_mem⟩ := exists_ltFun_of_isChain_finset k s' hcard' hpair'
    have hlast_mem : f (Fin.last k) ∈ s' := hf_mem (Fin.last k)
    have hlast_ne : f (Fin.last k) ≠ m := fun h ↦ (Finset.mem_erase.mp (h ▸ hlast_mem)).1 rfl
    have hlast_lt : f (Fin.last k) < m :=
      hmax (f (Fin.last k)) (Finset.erase_subset m s hlast_mem) hlast_ne
    refine ⟨fun i ↦ if h : i.val < k + 1 then f ⟨i.val, h⟩ else m, fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs with h1 h2 h2
      · exact hf_step ⟨i.val, by omega⟩
      · have heq : (⟨i.val, h1⟩ : Fin (k + 1)) = Fin.last k := by
          ext; change i.val = k; omega
        rw [heq]
        exact hlast_lt
      · omega
      · omega
    · dsimp only
      split_ifs
      · exact Finset.erase_subset m s (hf_mem _)
      · exact hm

private lemma exists_ltSeries_of_isChain_finset {α : Type*} [PartialOrder α]
    (k : ℕ) (s : Finset α) (hcard : s.card = k + 1)
    (hpair : (s : Set α).Pairwise (fun a b ↦ a < b ∨ b < a)) :
    ∃ c : LTSeries α, c.length = k ∧ ∀ i, c i ∈ s := by
  obtain ⟨f, hf_step, hf_mem⟩ := exists_ltFun_of_isChain_finset k s hcard hpair
  exact ⟨⟨k, f, hf_step⟩, rfl, hf_mem⟩

section ProjectivePolarSpaceAPI

variable {P L : Type*} [Membership P L] {n : ℕ} [hPPS : IsProjectivePolarSpace P L n]

private lemma chainHeight_Iic_le (X : SingularSubspace P L) :
    (Set.Iic X).chainHeight (· < ·) ≤ n + 1 := by
  classical
  rw [Set.chainHeight_eq_iSup]
  refine iSup_le fun ⟨t, _, ht_chain⟩ ↦ ?_
  by_contra hnot
  have hgt : ((n + 2 : ℕ) : ℕ∞) ≤ t.encard := by
    by_contra hle
    have h1 : t.encard < ((n + 2 : ℕ) : ℕ∞) := lt_of_not_ge hle
    have hne : t.encard ≠ ⊤ := ne_top_of_lt h1
    have h1' : t.encard.toNat < n + 2 := by
      exact_mod_cast (ENat.natCast_toNat hne).symm ▸ h1
    have h2 : t.encard ≤ ((n + 1 : ℕ) : ℕ∞) := by
      rw [← ENat.natCast_toNat hne]
      exact Nat.cast_le.mpr (by omega)
    exact hnot (by simpa [Nat.cast_add, Nat.cast_one] using h2)
  obtain ⟨s, hst, hscard⟩ : ∃ s : Finset (SingularSubspace P L), (s : Set _) ⊆ t ∧
      s.card = n + 2 := by
    by_cases hfin : t.Finite
    · have hle_card : n + 2 ≤ hfin.toFinset.card := by
        rw [hfin.encard_eq_coe_toFinset_card] at hgt
        exact_mod_cast hgt
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hle_card
      exact ⟨s, (Finset.coe_subset.mpr hs_sub).trans (by simp), hs_card⟩
    · exact Set.Infinite.exists_subset_card_eq hfin (n + 2)
  have hpair : (s : Set (SingularSubspace P L)).Pairwise (fun a b ↦ a < b ∨ b < a) :=
    fun a ha b hb hab ↦ ht_chain (hst ha) (hst hb) hab
  obtain ⟨c, hclen, -⟩ := exists_ltSeries_of_isChain_finset (n + 1) s hscard hpair
  have hle := hPPS.chain_length_le c
  omega

include hPPS in
private lemma chainHeight_Iic_ne_top (X : SingularSubspace P L) :
    (Set.Iic X).chainHeight (· < ·) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (chainHeight_Iic_le X)

private lemma one_le_chainHeight_Iic (X : SingularSubspace P L) :
    1 ≤ (Set.Iic X).chainHeight (· < ·) := by
  have hmem : (⊥ : SingularSubspace P L) ∈ Set.Iic X := Set.mem_Iic.mpr bot_le
  have hchain : IsChain (· < ·) ({⊥} : Set (SingularSubspace P L)) :=
    fun _ hx _ hy hne ↦ absurd (hx.trans hy.symm) hne
  have hle : ({⊥} : Set (SingularSubspace P L)).encard ≤ (Set.Iic X).chainHeight (· < ·) := by
    rw [Set.chainHeight_eq_iSup]
    exact le_iSup (fun t : {t : Set (SingularSubspace P L) //
        t ⊆ Set.Iic X ∧ IsChain (· < ·) t} ↦ t.val.encard)
      ⟨{⊥}, Set.singleton_subset_iff.mpr hmem, hchain⟩
  simpa only [Set.encard_singleton] using hle

include hPPS in
private lemma rank_add_one_coe_eq_chainHeight (X : SingularSubspace P L) :
    ((X.rank + 1 : ℕ) : ℕ∞) = (Set.Iic X).chainHeight (· < ·) := by
  have hne : (Set.Iic X).chainHeight (· < ·) ≠ ⊤ := chainHeight_Iic_ne_top X
  have h1 : 1 ≤ ((Set.Iic X).chainHeight (· < ·)).toNat := by
    have := one_le_chainHeight_Iic X
    rw [← ENat.natCast_toNat hne] at this
    exact Nat.cast_le.mp this
  have hrank : X.rank + 1 = ((Set.Iic X).chainHeight (· < ·)).toNat := by
    rw [rank]
    exact Nat.sub_add_cancel h1
  rw [hrank, ENat.natCast_toNat hne]

include P L hPPS in
/-- Every projective polar space has rank at least `2`. -/
theorem two_le_rank : 2 ≤ n := by
  obtain ⟨p⟩ := hPPS.nonempty_points
  obtain ⟨l, _⟩ := hPPS.one_le_linesThrough p
  obtain ⟨p₁, p₂, _, hp₁, hp₂, _, hne, _⟩ := hPPS.three_le_pointsOn l
  have hlt1 : (⊥ : SingularSubspace P L) < pointSubspace L p₁ :=
    lt_of_le_of_ne bot_le fun h ↦
      mem_bot.mp (h ▸ (mem_pointSubspace_iff (L := L)).mpr rfl)
  have hlt2 : pointSubspace L p₁ < lineSubspace L l :=
    lt_of_le_of_ne (pointSubspace_le_iff.mpr hp₁) fun h ↦
      hne ((mem_pointSubspace_iff (L := L)).mp
        (h ▸ (mem_lineSubspace_iff (L := L)).mpr hp₂)).symm
  let c : LTSeries (SingularSubspace P L) :=
    ⟨2, ![⊥, pointSubspace L p₁, lineSubspace L l], fun i ↦ by
      fin_cases i
      · exact hlt1
      · exact hlt2⟩
  exact hPPS.chain_length_le c

include P L hPPS in
/-- Alias of `PolarSpace.SingularSubspace.two_le_rank`. -/
theorem two_le_rank_of_isProjectivePolarSpace : 2 ≤ n :=
  two_le_rank (P := P) (L := L)

/-- Every singular subspace has projective rank at most `n`. -/
theorem rank_le (X : SingularSubspace P L) : X.rank ≤ n := by
  have h1 : ((X.rank + 1 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
    rw [rank_add_one_coe_eq_chainHeight X]
    simpa [Nat.cast_add, Nat.cast_one] using chainHeight_Iic_le X
  have h2 : X.rank + 1 ≤ n + 1 := Nat.cast_le.mp h1
  omega

/-- The empty singular subspace `⊥` has rank `0`. -/
@[simp] theorem rank_bot : (⊥ : SingularSubspace P L).rank = 0 := by
  have hIic : Set.Iic (⊥ : SingularSubspace P L) = {⊥} := Set.Iic_bot
  have hch : ({⊥} : Set (SingularSubspace P L)).chainHeight (· < ·) = 1 := by
    rw [Set.chainHeight_eq_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨t, ht, _⟩ ↦ ?_
      calc t.encard ≤ ({⊥} : Set (SingularSubspace P L)).encard := Set.encard_le_encard ht
        _ = 1 := Set.encard_singleton _
    · have hchain : IsChain (· < ·) ({⊥} : Set (SingularSubspace P L)) :=
        fun _ hx _ hy hne ↦ absurd (hx.trans hy.symm) hne
      rw [← Set.encard_singleton (⊥ : SingularSubspace P L)]
      exact le_iSup (fun t : {t : Set (SingularSubspace P L) //
            t ⊆ {⊥} ∧ IsChain (· < ·) t} ↦ t.val.encard)
          ⟨{⊥}, Set.Subset.rfl, hchain⟩
  simp [rank, hIic, hch]

include hPPS in
/-- Strict inclusion of singular subspaces strictly increases rank. -/
theorem rank_lt_rank_of_lt {X Y : SingularSubspace P L} (h : X < Y) : X.rank < Y.rank := by
  have hch : ((X.rank + 1 : ℕ) : ℕ∞) ≤ (Set.Iic X).chainHeight (· < ·) :=
    (rank_add_one_coe_eq_chainHeight X).le
  obtain ⟨t, ht_sub, ht_enc, ht_chain⟩ :=
    Set.exists_isChain_of_le_chainHeight (X.rank + 1) hch
  have hYt : Y ∉ t := fun hy ↦ h.not_ge (ht_sub hy)
  have ht_sub' : insert Y t ⊆ Set.Iic Y := by
    intro Z hZ
    rcases Set.mem_insert_iff.mp hZ with rfl | hZt
    · exact Set.mem_Iic.mpr le_rfl
    · exact Set.mem_Iic.mpr ((ht_sub hZt).trans h.le)
  have ht_chain' : IsChain (· < ·) (insert Y t) :=
    ht_chain.insert fun Z hZt _ ↦ Or.inr ((ht_sub hZt).trans_lt h)
  have henc : (insert Y t).encard = ((X.rank + 2 : ℕ) : ℕ∞) := by
    rw [Set.encard_insert_of_notMem hYt, ht_enc]
    push_cast
    rfl
  have hle : ((X.rank + 2 : ℕ) : ℕ∞) ≤ (Set.Iic Y).chainHeight (· < ·) := by
    rw [← henc, Set.chainHeight_eq_iSup]
    exact le_iSup (fun s : {s : Set (SingularSubspace P L) //
        s ⊆ Set.Iic Y ∧ IsChain (· < ·) s} ↦ s.val.encard)
      ⟨insert Y t, ht_sub', ht_chain'⟩
  rw [← rank_add_one_coe_eq_chainHeight Y] at hle
  have hnat := Nat.cast_le (α := ℕ∞).mp hle
  omega

include hPPS in
/-- Monotonicity of `SingularSubspace.rank`. -/
theorem rank_mono {X Y : SingularSubspace P L} (h : X ≤ Y) : X.rank ≤ Y.rank := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (rank_lt_rank_of_lt hlt).le

include hPPS in
/-- Two nested singular subspaces of equal rank are equal. -/
theorem eq_of_le_of_rank_eq {X Y : SingularSubspace P L} (h : X ≤ Y) (hr : X.rank = Y.rank) :
    X = Y := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rfl
  · exact absurd hr (ne_of_lt (rank_lt_rank_of_lt hlt))

include hPPS in
/-- A singular subspace has positive rank iff it is not `⊥`. -/
theorem rank_pos_iff_ne_bot {X : SingularSubspace P L} : 0 < X.rank ↔ X ≠ ⊥ := by
  refine ⟨fun h hbot ↦ by simp [hbot] at h, fun hne ↦ ?_⟩
  rw [← rank_bot (P := P) (L := L)]
  exact rank_lt_rank_of_lt (bot_lt_iff_ne_bot.mpr hne)

include hPPS in
/-- Every point subspace `{p}` has rank `1`. -/
@[simp] theorem rank_pointSubspace (p : P) : (pointSubspace L p).rank = 1 := by
  have hge : 1 ≤ (pointSubspace L p).rank :=
    rank_pos_iff_ne_bot.mpr fun h ↦
      mem_bot.mp (h ▸ (mem_pointSubspace_iff (L := L)).mpr rfl)
  have hIic : Set.Iic (pointSubspace L p) = {⊥, pointSubspace L p} := by
    ext X
    simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hX ↦ ?_, ?_⟩
    · by_cases hp : p ∈ X
      · exact Or.inr (le_antisymm hX (pointSubspace_le_iff.mpr hp))
      · refine Or.inl (ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ (mem_bot.mp hq).elim⟩)
        have hqp : q = p := (mem_pointSubspace_iff (L := L)).mp (hX hq)
        exact absurd (hqp ▸ hq) hp
    · rintro (rfl | rfl)
      · exact bot_le
      · exact le_rfl
  have hle : (Set.Iic (pointSubspace L p)).chainHeight (· < ·) ≤ 2 := by
    calc (Set.Iic (pointSubspace L p)).chainHeight (· < ·)
        ≤ (Set.Iic (pointSubspace L p)).encard := Set.chainHeight_le_encard _ _
      _ = ({⊥, pointSubspace L p} : Set (SingularSubspace P L)).encard := by rw [hIic]
      _ ≤ ({pointSubspace L p} : Set (SingularSubspace P L)).encard + 1 :=
          Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; norm_num
  rw [← rank_add_one_coe_eq_chainHeight (pointSubspace L p)] at hle
  have hnat : (pointSubspace L p).rank + 1 ≤ 2 := by exact_mod_cast hle
  omega

include hPPS in
/-- Every singular subspace of rank `1` is a point subspace `{p}`. -/
theorem eq_pointSubspace_of_rank_one {X : SingularSubspace P L} (h : X.rank = 1) :
    ∃ p : P, X = pointSubspace L p := by
  have hne : X ≠ ⊥ := rank_pos_iff_ne_bot.mp (h ▸ Nat.one_pos)
  obtain ⟨p, hp⟩ : ∃ p : P, p ∈ X := by
    by_contra hnone
    push Not at hnone
    exact hne (ext fun x ↦ ⟨fun hx ↦ absurd hx (hnone x), fun hx ↦ (mem_bot.mp hx).elim⟩)
  exact ⟨p, (eq_of_le_of_rank_eq (pointSubspace_le_iff.mpr hp) (by simp [h])).symm⟩

include hPPS in
/-- Every line subspace `{p | p ∈ l}` has rank `2`. -/
@[simp] theorem rank_lineSubspace (l : L) : (lineSubspace L l).rank = 2 := by
  obtain ⟨p₁, p₂, _, hp₁, hp₂, _, hne, _⟩ := IsPolarSpace.three_le_pointsOn (P := P) l
  have hlt1 : pointSubspace L p₁ < lineSubspace L l := by
    refine lt_of_le_of_ne (pointSubspace_le_iff.mpr hp₁) fun h ↦ ?_
    have : p₂ ∈ pointSubspace L p₁ := h ▸ (mem_lineSubspace_iff (L := L)).mpr hp₂
    exact hne ((mem_pointSubspace_iff (L := L)).mp this).symm
  have hge : 2 ≤ (lineSubspace L l).rank := by
    have := rank_lt_rank_of_lt hlt1
    rw [rank_pointSubspace] at this
    omega
  have hle : (lineSubspace L l).rank ≤ 2 := by
    by_contra hgt
    have hch : ((4 : ℕ) : ℕ∞) ≤ (Set.Iic (lineSubspace L l)).chainHeight (· < ·) := by
      rw [← rank_add_one_coe_eq_chainHeight (lineSubspace L l)]
      exact Nat.cast_le.mpr (by omega)
    obtain ⟨t, ht_sub, ht_enc, ht_chain⟩ := Set.exists_isChain_of_le_chainHeight 4 hch
    have hfin : t.Finite := Set.finite_of_encard_eq_coe ht_enc
    let f := hfin.toFinset
    have hfcard : f.card = 3 + 1 := by
      exact_mod_cast (by rw [← hfin.encard_eq_coe_toFinset_card, ht_enc] :
        ((f.card : ℕ) : ℕ∞) = ((4 : ℕ) : ℕ∞))
    have hfpair : (f : Set (SingularSubspace P L)).Pairwise (fun a b ↦ a < b ∨ b < a) :=
      fun a ha b hb hab ↦ ht_chain (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) hab
    obtain ⟨c, hclen, hc_mem⟩ := exists_ltSeries_of_isChain_finset 3 f hfcard hfpair
    have hle_c : ∀ i, c i ≤ lineSubspace L l := fun i ↦
      ht_sub (hfin.mem_toFinset.mp (hc_mem i))
    have hc01 : c ⟨0, by omega⟩ < c ⟨1, by omega⟩ :=
      c.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hc12 : c ⟨1, by omega⟩ < c ⟨2, by omega⟩ :=
      c.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hc23 : c ⟨2, by omega⟩ < c ⟨3, by omega⟩ :=
      c.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hc1_ne : c ⟨1, by omega⟩ ≠ ⊥ := ne_of_gt (bot_le.trans_lt hc01)
    have hc2_ne : c ⟨2, by omega⟩ ≠ ⊥ := ne_of_gt (bot_le.trans_lt (hc01.trans hc12))
    have hc2_lt : c ⟨2, by omega⟩ < lineSubspace L l :=
      hc23.trans_le (hle_c ⟨3, by omega⟩)
    have hc1_lt : c ⟨1, by omega⟩ < lineSubspace L l := hc12.trans hc2_lt
    have is_pt : ∀ {X : SingularSubspace P L}, X ≠ ⊥ → X < lineSubspace L l →
        ∃ p : P, X = pointSubspace L p := by
      intro X hXbot hXl
      obtain ⟨x, hx⟩ : ∃ x, x ∈ X := by
        by_contra hnone
        push Not at hnone
        exact hXbot (ext fun z ↦ ⟨fun hz ↦ absurd hz (hnone z), fun hz ↦ (mem_bot.mp hz).elim⟩)
      refine ⟨x, ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ (mem_pointSubspace_iff (L := L)).mp hz ▸ hx⟩⟩
      by_contra hzx
      have hxl : x ∈ l := hXl.le hx
      have hzl : z ∈ l := hXl.le hz
      have hline : lineSubspace L l ≤ X := fun w hw ↦ X.mem_of_line hzx hz hx hzl hxl hw
      exact hXl.not_ge hline
    obtain ⟨a, ha⟩ := is_pt hc1_ne hc1_lt
    obtain ⟨b, hb⟩ := is_pt hc2_ne hc2_lt
    rw [ha, hb] at hc12
    have hab : a = b := (mem_pointSubspace_iff (L := L)).mp (hc12.le rfl)
    exact hc12.ne (by subst hab; rfl)
  omega

include hPPS in
/-- Every singular subspace of rank `2` is a line subspace `{p | p ∈ l}`. -/
theorem eq_lineSubspace_of_rank_two {X : SingularSubspace P L} (h : X.rank = 2) :
    ∃ l : L, X = lineSubspace L l := by
  have hne : X ≠ ⊥ := rank_pos_iff_ne_bot.mp (by omega)
  obtain ⟨p, hp⟩ : ∃ p, p ∈ X := by
    by_contra hnone
    push Not at hnone
    exact hne (ext fun z ↦ ⟨fun hz ↦ absurd hz (hnone z), fun hz ↦ (mem_bot.mp hz).elim⟩)
  have hlt : pointSubspace L p < X := lt_of_le_of_ne (pointSubspace_le_iff.mpr hp) fun heq ↦ by
    have hr := congrArg rank heq
    rw [rank_pointSubspace, h] at hr
    omega
  obtain ⟨q, hqX, hqp⟩ : ∃ q ∈ X, q ≠ p := by
    by_contra hnone
    push Not at hnone
    exact hlt.not_ge fun z hz ↦ (mem_pointSubspace_iff (L := L)).mpr (hnone z hz)
  obtain ⟨l, hpl, hql⟩ := X.collinear hp hqX
  have hlX : lineSubspace L l ≤ X := fun r hr ↦ X.mem_of_line hqp.symm hp hqX hpl hql hr
  exact ⟨l, (eq_of_le_of_rank_eq hlX (by simp [h])).symm⟩

namespace Sub

include hPPS in
/-- Well-foundedness of `<` on `SingularSubspace.Sub M`. -/
instance instWellFoundedLT (M : SingularSubspace P L) : WellFoundedLT (Sub M) :=
  Subrelation.wf
    (r := InvImage (· < ·) (fun X : Sub M ↦ X.val.rank))
    (fun {X Y : Sub M} (h : X < Y) ↦ rank_lt_rank_of_lt h)
    (InvImage.wf (fun X : Sub M ↦ X.val.rank) (wellFounded_lt (α := ℕ)))

include hPPS in
/-- Well-foundedness of `>` on `SingularSubspace.Sub M`. -/
instance instWellFoundedGT (M : SingularSubspace P L) : WellFoundedGT (Sub M) :=
  Subrelation.wf
    (r := InvImage (· < ·) (fun X : Sub M ↦ M.rank - X.val.rank))
    (fun {X Y : Sub M} (h : X > Y) ↦ by
      have h1 : Y.val.rank < X.val.rank := rank_lt_rank_of_lt h
      have h2 : X.val.rank ≤ M.rank := rank_mono X.le'
      change M.rank - X.val.rank < M.rank - Y.val.rank
      omega)
    (InvImage.wf (fun X : Sub M ↦ M.rank - X.val.rank) (wellFounded_lt (α := ℕ)))

end Sub

include hPPS in
/-- Existence of a composition series between any two nested singular subspaces `A ≤ B` in
`Sub M`. -/
theorem exists_compositionSeries_Icc {M : SingularSubspace P L} {A B : Sub M} (hAB : A ≤ B) :
    ∃ s : CompositionSeries (Sub M), s.head = A ∧ s.last = B := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · exact ⟨⟨0, fun _ ↦ A, nofun⟩, rfl, rfl⟩
  · let s₀ : LTSeries (Sub M) :=
      ⟨1, ![A, B], fun i ↦ by fin_cases i; exact hlt⟩
    obtain ⟨t, i, hti, hi0, hilast⟩ := s₀.exists_relSeries_covBy
    refine ⟨t, ?_, ?_⟩
    · change t 0 = A
      rw [← hi0]
      exact congrFun hti 0
    · change t (Fin.last _) = B
      rw [← hilast]
      exact congrFun hti (Fin.last 1)

include hPPS in
private lemma exists_compositionSeries_bot_top (Z : SingularSubspace P L) :
    ∃ s : CompositionSeries (Sub Z), s.head = ⊥ ∧ s.last = ⊤ ∧ s.length = Z.rank := by
  have hch : ((Z.rank + 1 : ℕ) : ℕ∞) ≤ (Set.Iic Z).chainHeight (· < ·) :=
    (rank_add_one_coe_eq_chainHeight Z).le
  obtain ⟨t, ht_sub, ht_enc, ht_chain⟩ := Set.exists_isChain_of_le_chainHeight (Z.rank + 1) hch
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht_enc
  let f := hfin.toFinset
  have hfcard : f.card = Z.rank + 1 := by
    exact_mod_cast (by rw [← hfin.encard_eq_coe_toFinset_card, ht_enc] :
      ((f.card : ℕ) : ℕ∞) = ((Z.rank + 1 : ℕ) : ℕ∞))
  have hfpair : (f : Set (SingularSubspace P L)).Pairwise (fun a b ↦ a < b ∨ b < a) :=
    fun a ha b hb hab ↦ ht_chain (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) hab
  obtain ⟨c, hclen, hc_mem⟩ := exists_ltSeries_of_isChain_finset Z.rank f hfcard hfpair
  let c' : LTSeries (Sub Z) :=
    ⟨c.length, fun i ↦ ⟨c i, ht_sub (hfin.mem_toFinset.mp (hc_mem i))⟩, fun i ↦ c.step i⟩
  obtain ⟨s₀, emb, -, hshead, hslast⟩ := c'.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot
  let s : CompositionSeries (Sub Z) := s₀
  refine ⟨s, hshead, hslast, le_antisymm ?_ ?_⟩
  · let u : Set (SingularSubspace P L) := Set.range fun i ↦ (s i).val
    have hu_sub : u ⊆ Set.Iic Z := by rintro _ ⟨i, rfl⟩; exact (s i).le'
    have hu_chain : IsChain (· < ·) u := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rcases lt_or_gt_of_ne (a := i) (b := j) (fun h ↦ hij (by rw [h])) with h | h
      · exact Or.inl (s.strictMono h)
      · exact Or.inr (s.strictMono h)
    have hcard : u.encard = ((s.length + 1 : ℕ) : ℕ∞) := by
      have hinj : Function.Injective fun i : Fin (s.length + 1) ↦ (s i).val :=
        fun _ _ h ↦ s.injective (Sub.val_injective h)
      rw [Function.Injective.encard_range hinj, ENat.card_eq_coe_natCard, Nat.card_fin]
    have hle_ch : ((s.length + 1 : ℕ) : ℕ∞) ≤ ((Z.rank + 1 : ℕ) : ℕ∞) := by
      rw [rank_add_one_coe_eq_chainHeight Z, ← hcard, Set.chainHeight_eq_iSup]
      exact le_iSup (fun r : {r : Set (SingularSubspace P L) //
          r ⊆ Set.Iic Z ∧ IsChain (· < ·) r} ↦ r.val.encard) ⟨u, hu_sub, hu_chain⟩
    have := Nat.cast_le (α := ℕ∞).mp hle_ch
    omega
  · have hle_card := Fintype.card_le_of_injective emb emb.injective
    simp only [Fintype.card_fin] at hle_card
    have hc'len : c'.length = Z.rank := hclen
    change c'.length + 1 ≤ s.length + 1 at hle_card
    omega

include hPPS in
/-- Every composition series `s` in `Sub M` satisfies
`s.length + s.head.val.rank = s.last.val.rank`. -/
theorem length_compositionSeries_eq {M : SingularSubspace P L} (s : CompositionSeries (Sub M)) :
    s.length + s.head.val.rank = s.last.val.rank := by
  have hs_le : ∀ i : Fin (s.length + 1), s i ≤ s.last := fun i ↦ s.le_last i
  let s_top : CompositionSeries (Sub s.last.val) :=
    ⟨s.length, fun i ↦ ⟨(s i).val, hs_le i⟩, fun i ↦ by
      have hstep : (s i.castSucc).val ⋖ (s i.succ).val :=
        Sub.covBy_iff_val_covBy.mp (s.step i)
      exact Sub.covBy_iff_val_covBy.mpr hstep⟩
  obtain ⟨t₁, ht₁_head, ht₁_last, ht₁_len⟩ := exists_compositionSeries_bot_top s.head.val
  have hhead_le : s.head.val ≤ s.last.val := s.head_le (Fin.last _)
  let t₁' : CompositionSeries (Sub s.last.val) :=
    ⟨t₁.length, fun i ↦ ⟨(t₁ i).val, (t₁ i).le'.trans hhead_le⟩, fun i ↦ by
      have hstep : (t₁ i.castSucc).val ⋖ (t₁ i.succ).val :=
        Sub.covBy_iff_val_covBy.mp (t₁.step i)
      exact Sub.covBy_iff_val_covBy.mpr hstep⟩
  have hconn : t₁'.last = s_top.head := by
    apply Sub.val_injective
    change (t₁.last).val = s.head.val
    rw [ht₁_last, Sub.val_top]
  let sm := t₁'.smash s_top hconn
  obtain ⟨t₂, ht₂_head, ht₂_last, ht₂_len⟩ := exists_compositionSeries_bot_top s.last.val
  have heq_head : sm.head = t₂.head := by
    apply Sub.val_injective
    rw [RelSeries.head_smash]
    change (t₁.head).val = (t₂.head).val
    rw [ht₁_head, ht₂_head, Sub.val_bot, Sub.val_bot]
  have heq_last : sm.last = t₂.last := by
    apply Sub.val_injective
    rw [RelSeries.last_smash]
    change s.last.val = (t₂.last).val
    rw [ht₂_last, Sub.val_top]
  obtain ⟨f, -⟩ := CompositionSeries.jordan_holder sm t₂ heq_head heq_last
  have hcards := Fintype.card_congr f
  simp only [Fintype.card_fin, sm, RelSeries.smash_length] at hcards
  change t₁.length + s.length = t₂.length at hcards
  omega

include hPPS in
/-- If `X ⋖ Y` in `SingularSubspace P L`, then `X.rank + 1 = Y.rank`. -/
theorem rank_succ_of_covBy {X Y : SingularSubspace P L} (h : X ⋖ Y) : X.rank + 1 = Y.rank := by
  let s : CompositionSeries (Sub Y) :=
    ⟨1, ![⟨X, h.le⟩, ⊤], fun i ↦ by
      fin_cases i
      exact Sub.covBy_iff_val_covBy.mpr h⟩
  have hr := length_compositionSeries_eq s
  change 1 + X.rank = Y.rank at hr
  omega

include hPPS in
/-- Covering `X ⋖ Y` is equivalent to `X ≤ Y` and `X.rank + 1 = Y.rank`. -/
theorem covBy_iff_le_and_rank_succ {X Y : SingularSubspace P L} :
    X ⋖ Y ↔ X ≤ Y ∧ X.rank + 1 = Y.rank := by
  refine ⟨fun h ↦ ⟨h.le, rank_succ_of_covBy h⟩, fun ⟨hle, hr⟩ ↦ ⟨lt_of_le_of_ne hle fun h ↦ by
      subst h; omega, fun Z hXZ hZY ↦ ?_⟩⟩
  have h1 := rank_lt_rank_of_lt hXZ
  have h2 := rank_lt_rank_of_lt hZY
  omega

include hPPS in
/-- If `X < Y`, then there exist `Z` covering `X` with `Z ≤ Y` and `W` covered by `Y` with
`X ≤ W`. -/
theorem exists_covBy_of_lt {X Y : SingularSubspace P L} (h : X < Y) :
    (∃ Z : SingularSubspace P L, X ⋖ Z ∧ Z ≤ Y) ∧
      (∃ W : SingularSubspace P L, X ≤ W ∧ W ⋖ Y) := by
  obtain ⟨s, hs_head, hs_last⟩ :=
    exists_compositionSeries_Icc (M := Y) (A := ⟨X, h.le⟩) (B := ⊤) le_top
  have hlen : 0 < s.length := by
    have hr := length_compositionSeries_eq s
    rw [hs_head, hs_last] at hr
    have hlt := rank_lt_rank_of_lt h
    change s.length + X.rank = Y.rank at hr
    omega
  refine ⟨⟨(s ⟨1, by omega⟩).val, ?_, (s ⟨1, by omega⟩).le'⟩,
      ⟨(s ⟨s.length - 1, by omega⟩).val, ?_, ?_⟩⟩
  · have h0 := s.step ⟨0, hlen⟩
    have hcast : (⟨0, hlen⟩ : Fin s.length).castSucc = ⟨0, by omega⟩ := rfl
    have hsucc : (⟨0, hlen⟩ : Fin s.length).succ = ⟨1, by omega⟩ := rfl
    rw [hcast, hsucc] at h0
    have h0' := Sub.covBy_iff_val_covBy.mp h0
    have hs0 : (s ⟨0, by omega⟩).val = X := congrArg Sub.val hs_head
    rwa [hs0] at h0'
  · have hs0 : (⟨X, h.le⟩ : Sub Y) ≤ s ⟨s.length - 1, by omega⟩ := by
      rw [← hs_head]
      exact s.head_le _
    exact hs0
  · have hlast := s.step ⟨s.length - 1, Nat.sub_lt hlen Nat.one_pos⟩
    have hcast : (⟨s.length - 1, Nat.sub_lt hlen Nat.one_pos⟩ : Fin s.length).castSucc =
        ⟨s.length - 1, by omega⟩ := rfl
    have hsucc : (⟨s.length - 1, Nat.sub_lt hlen Nat.one_pos⟩ : Fin s.length).succ =
        Fin.last s.length := by
      ext; simp; omega
    rw [hcast, hsucc] at hlast
    have hlast' := Sub.covBy_iff_val_covBy.mp hlast
    have hsl : (s (Fin.last s.length)).val = Y := congrArg Sub.val hs_last
    rwa [hsl] at hlast'

private lemma covBy_of_orderIso_Icc {α : Type*} [PartialOrder α] {u₁ v₁ u₂ v₂ : α}
    (e : Set.Icc u₁ v₁ ≃o Set.Icc u₂ v₂) {x y : Set.Icc u₁ v₁} (hxy : x.val ⋖ y.val) :
    (e x).val ⋖ (e y).val := by
  refine ⟨e.strictMono hxy.lt, fun z hxz hzy ↦ ?_⟩
  have hz : z ∈ Set.Icc u₂ v₂ :=
    ⟨(e x).prop.1.trans hxz.le, hzy.le.trans (e y).prop.2⟩
  let w := e.symm ⟨z, hz⟩
  have hxw : x.val < w.val := by
    have : e x < ⟨z, hz⟩ := hxz
    simpa [w] using e.symm.strictMono this
  have hwy : w.val < y.val := by
    have : ⟨z, hz⟩ < e y := hzy
    simpa [w] using e.symm.strictMono this
  exact hxy.2 hxw hwy

include hPPS in
/-- **Grassmann modularity formula**: for perpendicular singular subspaces `X` and `Y`,
`rk(supOfIsPerp h) + rk(X ⊓ Y) = rk(X) + rk(Y)`. -/
theorem rank_supOfIsPerp_add_rank_inf_eq {X Y : SingularSubspace P L} (h : X.IsPerp Y) :
    (supOfIsPerp h).rank + (X ⊓ Y).rank = X.rank + Y.rank := by
  let M := supOfIsPerp h
  let A : Sub M := ⟨X, le_supOfIsPerp_left h⟩
  let B : Sub M := ⟨Y, le_supOfIsPerp_right h⟩
  have hAB_top : A ⊔ B = ⊤ := Sub.val_injective (by simp [M, A, B])
  obtain ⟨s, hs_head, hs_last⟩ := exists_compositionSeries_Icc (inf_le_left : A ⊓ B ≤ A)
  let e := infIccOrderIsoIccSup A B
  have hs_mem : ∀ i : Fin (s.length + 1), s i ∈ Set.Icc (A ⊓ B) A := fun i ↦
    ⟨hs_head ▸ s.head_le i, hs_last ▸ s.le_last i⟩
  let t : CompositionSeries (Sub M) :=
    ⟨s.length, fun i ↦ (e ⟨s i, hs_mem i⟩).val,
     fun i ↦ covBy_of_orderIso_Icc e (s.step i)⟩
  have ht_head : t.head = B := by
    apply Sub.val_injective
    change ((s.head ⊔ B : Sub M)).val = B.val
    rw [hs_head, sup_eq_right.mpr inf_le_right]
  have ht_last : t.last = ⊤ := by
    apply Sub.val_injective
    change ((s.last ⊔ B : Sub M)).val = (⊤ : Sub M).val
    rw [hs_last, hAB_top]
  have hs_len : s.length + (X ⊓ Y).rank = X.rank := by
    have h0 := length_compositionSeries_eq s
    rw [hs_head, hs_last] at h0
    exact h0
  have ht_len : s.length + Y.rank = (supOfIsPerp h).rank := by
    have h0 := length_compositionSeries_eq t
    rw [ht_head, ht_last] at h0
    exact h0
  omega

include hPPS in
/-- Intersecting a singular subspace `X` with `p^⊥` (when `p ∉ X^⊥`) produces a hyperplane of `X`
(`X.infSetPerp (pointSubspace L p) ⋖ X`). -/
theorem covBy_infSetPerp_pointSubspace {X : SingularSubspace P L} {p : P}
    (hp : ¬ ∀ x ∈ X, Collinear L x p) :
    X.infSetPerp (pointSubspace L p) ⋖ X := by
  let H := X.infSetPerp (pointSubspace L p)
  have hHX : H < X := by
    refine lt_of_le_of_ne (infSetPerp_le X _) fun heq ↦ ?_
    push Not at hp
    obtain ⟨x, hxX, hnx⟩ := hp
    have hxH : x ∈ H := heq.symm ▸ hxX
    exact hnx ((mem_infSetPerp_iff.mp hxH).2 p rfl).symm
  refine ⟨hHX, fun Z hHZ hZX ↦ ?_⟩
  obtain ⟨z₀, hz₀Z, hz₀H⟩ : ∃ z₀ ∈ Z, z₀ ∉ H := by
    by_contra hnone
    push Not at hnone
    exact hHZ.not_ge hnone
  have hz₀X : z₀ ∈ X := hZX.le hz₀Z
  have hnz₀ : ¬ Collinear L p z₀ := fun hcol ↦
    hz₀H (mem_infSetPerp_iff.mpr ⟨hz₀X, fun _ hu ↦ (mem_pointSubspace_iff (L := L)).mp hu ▸ hcol⟩)
  refine hZX.not_ge fun y hyX ↦ ?_
  by_cases hyH : y ∈ H
  · exact hHZ.le hyH
  · by_cases hyz₀ : y = z₀
    · exact hyz₀ ▸ hz₀Z
    · let l := IsPolarSpace.lineThrough hyz₀ (X.collinear hyX hz₀X)
      have hyl : y ∈ l := IsPolarSpace.mem_left_lineThrough hyz₀ _
      have hz₀l : z₀ ∈ l := IsPolarSpace.mem_right_lineThrough hyz₀ _
      have hw : ∃ w ∈ l, Collinear L p w := by
        rcases hPPS.collinear_or_existsUnique p l with hall | ⟨w, hw, -⟩
        · exact ⟨y, hyl, hall y hyl⟩
        · exact ⟨w, hw.1, hw.2⟩
      obtain ⟨w, hwl, hpw⟩ := hw
      have hwX : w ∈ X := X.mem_of_line hyz₀ hyX hz₀X hyl hz₀l hwl
      have hwH : w ∈ H :=
        mem_infSetPerp_iff.mpr ⟨hwX, fun _ hu ↦ (mem_pointSubspace_iff (L := L)).mp hu ▸ hpw⟩
      have hwz₀ : w ≠ z₀ := fun h ↦ hnz₀ (h ▸ hpw)
      exact Z.mem_of_line hwz₀ (hHZ.le hwH) hz₀Z hwl hz₀l hyl

include hPPS in
/-- Additive form of the rank-symmetry identity for `infSetPerp`:
`X.rank + (Y.infSetPerp X).rank = Y.rank + (X.infSetPerp Y).rank`. -/
theorem rank_add_infSetPerp_comm (X Y : SingularSubspace P L) :
    X.rank + (Y.infSetPerp X).rank = Y.rank + (X.infSetPerp Y).rank := by
  suffices h : ∀ (k : ℕ) (X Y : SingularSubspace P L), X.rank = k →
      X.rank + (Y.infSetPerp X).rank = Y.rank + (X.infSetPerp Y).rank from
    h X.rank X Y rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X Y hk
    by_cases hperp : X.IsPerp Y
    · have h1 : X.infSetPerp Y = X := ext fun z ↦
        ⟨fun hz ↦ (mem_infSetPerp_iff.mp hz).1,
         fun hz ↦ mem_infSetPerp_iff.mpr ⟨hz, fun y hy ↦ (hperp z hz y hy).symm⟩⟩
      have h2 : Y.infSetPerp X = Y := ext fun z ↦
        ⟨fun hz ↦ (mem_infSetPerp_iff.mp hz).1,
         fun hz ↦ mem_infSetPerp_iff.mpr ⟨hz, fun x hx ↦ hperp x hx z hz⟩⟩
      rw [h1, h2, Nat.add_comm]
    · simp only [isPerp_iff] at hperp
      push Not at hperp
      obtain ⟨x, hxX, y, hyY, hnxy⟩ := hperp
      let X' := X.infSetPerp (pointSubspace L y)
      let Y' := Y.infSetPerp (pointSubspace L x)
      have hX'_cov : X' ⋖ X := covBy_infSetPerp_pointSubspace fun h ↦ hnxy (h x hxX)
      have hY'_cov : Y' ⋖ Y := covBy_infSetPerp_pointSubspace fun h ↦ hnxy (h y hyY).symm
      have hX'_rk : X'.rank + 1 = X.rank := rank_succ_of_covBy hX'_cov
      have hY'_rk : Y'.rank + 1 = Y.rank := rank_succ_of_covBy hY'_cov
      have hxX' : x ∉ X' := fun hx' ↦ hnxy ((mem_infSetPerp_iff.mp hx').2 y rfl).symm
      have hyY' : y ∉ Y' := fun hy' ↦ hnxy ((mem_infSetPerp_iff.mp hy').2 x rfl)
      have hX_sup := supOfIsPerp_pointSubspace_eq_of_covBy hX'_cov hxX hxX'
      have hY_sup := supOfIsPerp_pointSubspace_eq_of_covBy hY'_cov hyY hyY'
      have hXY' : X'.infSetPerp Y' = X.infSetPerp Y := by
        refine ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨hzX', hzY'⟩ := mem_infSetPerp_iff.mp hz
          obtain ⟨hzX, hzy⟩ := mem_infSetPerp_iff.mp hzX'
          have hzy' : Collinear L y z := hzy y rfl
          refine mem_infSetPerp_iff.mpr ⟨hzX, fun w hwY ↦ ?_⟩
          let perpZ : Subspace P L := ⟨setPerp L {z}, isSubspace_setPerp {z}⟩
          have hY_toSub : Y.toSubspace =
              Y'.toSubspace ⊔ (pointSubspace L y).toSubspace :=
            (congrArg toSubspace hY_sup).symm.trans (toSubspace_supOfIsPerp _)
          have hle_perpZ : Y.toSubspace ≤ perpZ := by
            rw [hY_toSub]
            refine sup_le ?_ ?_
            · intro u hu w' hz'
              rw [Set.mem_singleton_iff.mp hz']
              exact (hzY' u hu).symm
            · intro u hu w' hz'
              rw [Set.mem_singleton_iff.mp hz', (mem_pointSubspace_iff (L := L)).mp hu]
              exact hzy'.symm
          exact (hle_perpZ hwY z rfl).symm
        · obtain ⟨hzX, hzY⟩ := mem_infSetPerp_iff.mp hz
          exact mem_infSetPerp_iff.mpr
            ⟨mem_infSetPerp_iff.mpr ⟨hzX, fun _ hu ↦
                (mem_pointSubspace_iff (L := L)).mp hu ▸ hzY y hyY⟩,
             fun u hu ↦ hzY u (hY'_cov.le hu)⟩
      have hYX' : Y'.infSetPerp X' = Y.infSetPerp X := by
        refine ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨hzY', hzX'⟩ := mem_infSetPerp_iff.mp hz
          obtain ⟨hzY, hzx⟩ := mem_infSetPerp_iff.mp hzY'
          have hzx' : Collinear L x z := hzx x rfl
          refine mem_infSetPerp_iff.mpr ⟨hzY, fun w hwX ↦ ?_⟩
          let perpZ : Subspace P L := ⟨setPerp L {z}, isSubspace_setPerp {z}⟩
          have hX_toSub : X.toSubspace =
              X'.toSubspace ⊔ (pointSubspace L x).toSubspace :=
            (congrArg toSubspace hX_sup).symm.trans (toSubspace_supOfIsPerp _)
          have hle_perpZ : X.toSubspace ≤ perpZ := by
            rw [hX_toSub]
            refine sup_le ?_ ?_
            · intro u hu w' hz'
              rw [Set.mem_singleton_iff.mp hz']
              exact (hzX' u hu).symm
            · intro u hu w' hz'
              rw [Set.mem_singleton_iff.mp hz', (mem_pointSubspace_iff (L := L)).mp hu]
              exact hzx'.symm
          exact (hle_perpZ hwX z rfl).symm
        · obtain ⟨hzY, hzX⟩ := mem_infSetPerp_iff.mp hz
          exact mem_infSetPerp_iff.mpr
            ⟨mem_infSetPerp_iff.mpr ⟨hzY, fun _ hu ↦
                (mem_pointSubspace_iff (L := L)).mp hu ▸ hzX x hxX⟩,
             fun u hu ↦ hzX u (hX'_cov.le hu)⟩
      have hlt_k : X'.rank < k := by omega
      have hrec := ih X'.rank hlt_k X' Y' rfl
      rw [hXY', hYX'] at hrec
      omega

include hPPS in
/-- Codimension symmetry for `infSetPerp`: `rk(X) - rk(X ∩ Y^⊥) = rk(Y) - rk(Y ∩ X^⊥)`. -/
theorem rank_sub_rank_infSetPerp_eq (X Y : SingularSubspace P L) :
    X.rank - (X.infSetPerp Y).rank = Y.rank - (Y.infSetPerp X).rank := by
  have h1 : (X.infSetPerp Y).rank ≤ X.rank := rank_mono (infSetPerp_le X Y)
  have h2 : (Y.infSetPerp X).rank ≤ Y.rank := rank_mono (infSetPerp_le Y X)
  have h3 := rank_add_infSetPerp_comm X Y
  omega

include hPPS in
/-- Symmetry of projection rank: `rk(X^Y) = rk(Y^X)` for all singular subspaces `X` and `Y`. -/
theorem rank_projSubspace_comm (X Y : SingularSubspace P L) :
    (X.projSubspace Y).rank = (Y.projSubspace X).rank := by
  have hinf₁ : X ⊓ (Y.infSetPerp X) = X ⊓ Y := ext fun z ↦
    ⟨fun ⟨hzX, hzY⟩ ↦ ⟨hzX, (mem_infSetPerp_iff.mp hzY).1⟩,
     fun ⟨hzX, hzY⟩ ↦ ⟨hzX, mem_infSetPerp_iff.mpr ⟨hzY, fun x hx ↦ X.collinear hx hzX⟩⟩⟩
  have hinf₂ : Y ⊓ (X.infSetPerp Y) = X ⊓ Y := ext fun z ↦
    ⟨fun ⟨hzY, hzX⟩ ↦ ⟨(mem_infSetPerp_iff.mp hzX).1, hzY⟩,
     fun ⟨hzX, hzY⟩ ↦ ⟨hzY, mem_infSetPerp_iff.mpr ⟨hzX, fun y hy ↦ Y.collinear hy hzY⟩⟩⟩
  have hr₁ := rank_supOfIsPerp_add_rank_inf_eq (isPerp_infSetPerp X Y)
  have hr₂ := rank_supOfIsPerp_add_rank_inf_eq (isPerp_infSetPerp Y X)
  rw [hinf₁] at hr₁
  rw [hinf₂] at hr₂
  have hcomm := rank_add_infSetPerp_comm X Y
  change (X.projSubspace Y).rank + (X ⊓ Y).rank = X.rank + (Y.infSetPerp X).rank at hr₁
  change (Y.projSubspace X).rank + (X ⊓ Y).rank = Y.rank + (X.infSetPerp Y).rank at hr₂
  omega

private lemma exists_rank_eq_n : ∃ M : SingularSubspace P L, M.rank = n := by
  obtain ⟨c, hc⟩ := hPPS.exists_chain_length
  refine ⟨c.last, le_antisymm (rank_le c.last) ?_⟩
  let u : Set (SingularSubspace P L) := Set.range c
  have hu_sub : u ⊆ Set.Iic c.last := by
    rintro _ ⟨i, rfl⟩
    exact c.strictMono.monotone (Fin.le_last i)
  have hu_chain : IsChain (· < ·) u := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rcases lt_or_gt_of_ne (a := i) (b := j) (fun h ↦ hij (by rw [h])) with h | h
    · exact Or.inl (c.strictMono h)
    · exact Or.inr (c.strictMono h)
  have hcard : u.encard = ((n + 1 : ℕ) : ℕ∞) := by
    rw [Function.Injective.encard_range c.strictMono.injective, ENat.card_eq_coe_natCard,
      Nat.card_fin, hc]
  have hle_ch : ((n + 1 : ℕ) : ℕ∞) ≤ ((c.last.rank + 1 : ℕ) : ℕ∞) := by
    rw [rank_add_one_coe_eq_chainHeight c.last, ← hcard, Set.chainHeight_eq_iSup]
    exact le_iSup (fun r : {r : Set (SingularSubspace P L) //
        r ⊆ Set.Iic c.last ∧ IsChain (· < ·) r} ↦ r.val.encard) ⟨u, hu_sub, hu_chain⟩
  have := Nat.cast_le (α := ℕ∞).mp hle_ch
  omega

/-- A singular subspace `M` is maximal (with respect to `≤`) iff `M.rank = n`. -/
theorem isMax_iff_rank_eq {M : SingularSubspace P L} : IsMax M ↔ M.rank = n := by
  refine ⟨fun hM ↦ ?_, fun hMrk X hMX ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_rank_eq_n (P := P) (L := L) (n := n)
    have hMN : M.projSubspace N = M :=
      le_antisymm (hM (le_projSubspace M N)) (le_projSubspace M N)
    have hle1 : (N.projSubspace M).rank ≤ n := rank_le (N.projSubspace M)
    have hle2 : N.rank ≤ (N.projSubspace M).rank := rank_mono (le_projSubspace N M)
    have hNM : (N.projSubspace M).rank = n := by omega
    have hcomm := rank_projSubspace_comm M N
    rw [hMN, hNM] at hcomm
    exact hcomm
  · have hle : X.rank ≤ n := rank_le X
    have hge : M.rank ≤ X.rank := rank_mono hMX
    exact (eq_of_le_of_rank_eq hMX (by omega)).ge

include hPPS in
/-- Every singular subspace `X` is contained in a maximal singular subspace of rank `n`. -/
theorem exists_le_isMax (X : SingularSubspace P L) :
    ∃ M : SingularSubspace P L, X ≤ M ∧ IsMax M := by
  suffices h : ∀ d : ℕ, ∀ X : SingularSubspace P L, n - X.rank = d →
      ∃ M : SingularSubspace P L, X ≤ M ∧ IsMax M from
    h (n - X.rank) X rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro X _
    by_cases hM : IsMax X
    · exact ⟨X, le_rfl, hM⟩
    · simp only [IsMax] at hM
      push Not at hM
      obtain ⟨Y, hXY, hnot⟩ := hM
      have hlt : X < Y := lt_of_le_not_ge hXY hnot
      have hrk : X.rank < Y.rank := rank_lt_rank_of_lt hlt
      have hYn : Y.rank ≤ n := rank_le Y
      obtain ⟨M, hYM, hMmax⟩ := ih (n - Y.rank) (by omega) Y rfl
      exact ⟨M, hXY.trans hYM, hMmax⟩

include hPPS in
/-- For every maximal singular subspace `M`, `M.setPerpSubspace = M.toSubspace`. -/
theorem setPerpSubspace_eq_of_isMax {M : SingularSubspace P L} (hM : IsMax M) :
    M.setPerpSubspace = M.toSubspace := by
  refine le_antisymm ?_ (le_setPerpSubspace M)
  intro p hp
  have hperp : M.IsPerp (pointSubspace L p) :=
    fun x hx _ hy ↦ (mem_pointSubspace_iff (L := L)).mp hy ▸ hp x hx
  have hle : supOfIsPerp hperp ≤ M := hM (le_supOfIsPerp_left hperp)
  exact hle (le_supOfIsPerp_right hperp rfl)

include hPPS in
/-- For every maximal singular subspace `M`, `setPerp L (M : Set P) = (M : Set P)`. -/
theorem setPerp_max_eq {M : SingularSubspace P L} (hM : IsMax M) :
    setPerp L (M : Set P) = (M : Set P) :=
  congrArg SetLike.coe (setPerpSubspace_eq_of_isMax hM)

end ProjectivePolarSpaceAPI

end SingularSubspace

end ProjectiveRank

end PolarSpace
