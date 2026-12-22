module

public import PaperLib.GroupTheory.RightAngledArtin.BlockDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.NoncommProd
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Servatius's Centralizer Theorem in Right-Angled Artin Groups

For a simple graph `Γ : SimpleGraph V` on an arbitrary vertex type `V`, this module establishes
Servatius's (1989) centralizer theorem in `Γ.RightAngledArtinGroup`:
- the commuting-vertex set `centralizerVerts Γ g` (`Z(g)`),
- Servatius's centralizer theorem for cyclically reduced elements
  (`centralizer_eq_closure_sup_parabolicSubgroup`, `centralizerEquivProd`,
  `centralizerEquivProd_symm_apply`),
- conjugation reduction to arbitrary elements (`exists_centralizer_equiv_prod`),
- the single-block and disjoint-clique corollaries (`centralizer_eq_zpowers_sup_parabolicSubgroup`,
  `centralizerSingleBlockEquivProd`, `centralizer_clique_mul_clique`), and
- necessity and positive witnesses on `⊥ : SimpleGraph (Fin 2)`, `pathGraph 4`, and
  `starGraph (2 : Fin 3)`.

## Main declarations
- `SimpleGraph.RightAngledArtinGroup.centralizerVerts`
- `SimpleGraph.RightAngledArtinGroup.mem_centralizerVerts_iff`
- `SimpleGraph.RightAngledArtinGroup.centralizer_eq_closure_sup_parabolicSubgroup`
- `SimpleGraph.RightAngledArtinGroup.centralizerEquivProd`
- `SimpleGraph.RightAngledArtinGroup.centralizerEquivProd_symm_apply`
- `SimpleGraph.RightAngledArtinGroup.exists_centralizer_equiv_prod`
- `SimpleGraph.RightAngledArtinGroup.centralizer_eq_zpowers_sup_parabolicSubgroup`
- `SimpleGraph.RightAngledArtinGroup.centralizerSingleBlockEquivProd`
- `SimpleGraph.RightAngledArtinGroup.centralizer_clique_mul_clique`
- `SimpleGraph.RightAngledArtinGroup.\
  raagGen_mem_centralizer_zpow_notMem_zpowers_sup_parabolicSubgroup`
- `SimpleGraph.RightAngledArtinGroup.centralizer_pathGraphFour_witness`
- `SimpleGraph.RightAngledArtinGroup.centralizer_starGraph_fin3_witness`

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SimpleGraph

namespace RightAngledArtinGroup

section ServatiusCentralizer

variable {V : Type*}

/-- The set `Z(g)` of vertices in `Γ` adjacent to every vertex in `support g`. -/
def centralizerVerts (Γ : SimpleGraph V) (g : Γ.RightAngledArtinGroup) : Set V :=
  {v : V | ∀ u ∈ support g, Γ.Adj u v}

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.centralizerVerts`. -/
theorem mem_centralizerVerts_iff {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup} {v : V} :
    v ∈ centralizerVerts Γ g ↔ ∀ u ∈ support g, Γ.Adj u v :=
  Iff.rfl

private lemma disjoint_support_centralizerVerts {Γ : SimpleGraph V}
    (g : Γ.RightAngledArtinGroup) :
    Disjoint (support g : Set V) (centralizerVerts Γ g) := by
  rw [Set.disjoint_left]
  intro v hvs hvc
  exact Γ.loopless.irrefl v (hvc v (Finset.mem_coe.mp hvs))

private lemma retractHom_eq_one_of_disjoint {Γ : SimpleGraph V} {U : Set V}
    {g : Γ.RightAngledArtinGroup} (hdisj : Disjoint (support g : Set V) U) :
    retractHom Γ U g = 1 := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
  induction W with
  | nil => simp
  | cons s W ih =>
    have hW_tail : IsReducedSyllableWord Γ W := hW.of_suffix ⟨[s], rfl⟩
    have hs_mem : s.1 ∈ support (evalSyllableWord Γ (s :: W)) :=
      (mem_support_evalSyllableWord_of_isReducedSyllableWord hW).mpr ⟨s, List.mem_cons_self, rfl⟩
    have hs_notU : s.1 ∉ U := Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr hs_mem)
    have htail_disj : Disjoint (support (evalSyllableWord Γ W) : Set V) U := by
      refine hdisj.mono_left fun v hv ↦ Finset.mem_coe.mpr ?_
      rw [mem_support_evalSyllableWord_of_isReducedSyllableWord hW]
      obtain ⟨t, htW, htv⟩ :=
        (mem_support_evalSyllableWord_of_isReducedSyllableWord hW_tail).mp (Finset.mem_coe.mp hv)
      exact ⟨t, List.mem_cons_of_mem _ htW, htv⟩
    rw [evalSyllableWord_cons, map_mul, map_zpow, retractHom_raagGen_of_notMem Γ U hs_notU,
      one_zpow, one_mul, ih hW_tail htail_disj]

private lemma eq_one_of_retractHom_eq_one {Γ : SimpleGraph V} {U : Set V}
    {g : Γ.RightAngledArtinGroup} (hg : (support g : Set V) ⊆ U)
    (hret : retractHom Γ U g = 1) : g = 1 := by
  obtain ⟨x, rfl⟩ := mem_parabolicSubgroup_def.mp (mem_parabolicSubgroup_iff_support_subset.mpr hg)
  rw [retractHom_induceHom_apply] at hret
  simp [hret]

private lemma induceHom_retractHom_eq_self {Γ : SimpleGraph V} {U : Set V}
    {g : Γ.RightAngledArtinGroup} (hg : (support g : Set V) ⊆ U) :
    induceHom Γ U (retractHom Γ U g) = g := by
  obtain ⟨x, rfl⟩ := mem_parabolicSubgroup_def.mp (mem_parabolicSubgroup_iff_support_subset.mpr hg)
  rw [retractHom_induceHom_apply]

private lemma prod_list_commute_pow {G : Type*} [Group G] {α : Type*}
    {b : α → G} (hb : ∀ i j, Commute (b i) (b j))
    (L : List α) (f g : α → ℤ) :
    (L.map (fun i ↦ b i ^ (f i + g i))).prod =
      (L.map (fun i ↦ b i ^ f i)).prod * (L.map (fun i ↦ b i ^ g i)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [zpow_add, ih]
    have hc : Commute (b a ^ g a) ((L.map (fun i ↦ b i ^ f i)).prod) := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact (hb a j).zpow_zpow _ _
    calc b a ^ f a * b a ^ g a * ((L.map (fun i ↦ b i ^ f i)).prod *
          (L.map (fun i ↦ b i ^ g i)).prod)
        = b a ^ f a * (b a ^ g a * (L.map (fun i ↦ b i ^ f i)).prod) *
            (L.map (fun i ↦ b i ^ g i)).prod := by simp only [mul_assoc]
      _ = b a ^ f a * ((L.map (fun i ↦ b i ^ f i)).prod * b a ^ g a) *
            (L.map (fun i ↦ b i ^ g i)).prod := by rw [hc.eq]
      _ = (b a ^ f a * (L.map (fun i ↦ b i ^ f i)).prod) *
            (b a ^ g a * (L.map (fun i ↦ b i ^ g i)).prod) := by simp only [mul_assoc]

private lemma isReducedSyllableWord_of_syllableLength_eq {Γ : SimpleGraph V}
    {U : List (Syllable V)} (hlen : syllableLength (evalSyllableWord Γ U) = U.length) :
    IsReducedSyllableWord Γ U := by
  by_contra hnot
  rw [isReducedSyllableWord_iff] at hnot
  push Not at hnot
  obtain ⟨i, j, hij, hv, hadj⟩ := hnot
  let pre := U.take i.val
  let mid := (U.drop (i.val + 1)).take (j.val - i.val - 1)
  let suf := U.drop (j.val + 1)
  have hU_eq : U = pre ++ U[i.val] :: mid ++ U[j.val] :: suf := by
    have h1 : U = U.take i.val ++ U[i.val] :: U.drop (i.val + 1) := by
      have := (List.take_append_drop i.val U).symm
      rwa [← List.cons_getElem_drop_succ (h := i.isLt)] at this
    have hlen_drop : j.val - i.val - 1 < (U.drop (i.val + 1)).length := by
      simp only [List.length_drop]; omega
    have h2 : U.drop (i.val + 1) =
        mid ++ (U.drop (i.val + 1))[j.val - i.val - 1]'hlen_drop ::
          (U.drop (i.val + 1)).drop (j.val - i.val - 1 + 1) := by
      have := (List.take_append_drop (j.val - i.val - 1) (U.drop (i.val + 1))).symm
      rwa [← List.cons_getElem_drop_succ (h := hlen_drop)] at this
    have hget : (U.drop (i.val + 1))[j.val - i.val - 1]'hlen_drop = U[j.val] := by
      rw [List.getElem_drop]; congr 1; omega
    have hdrop2 : (U.drop (i.val + 1)).drop (j.val - i.val - 1 + 1) = suf := by
      rw [List.drop_drop]; congr 1; omega
    rw [hget, hdrop2] at h2
    conv_lhs => rw [h1, h2]
    simp [pre, List.append_assoc]
  have hmid_adj : ∀ a ∈ mid, Γ.Adj (U[i.val]).1 a.1 := fun a ha ↦ by
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ha
    have hr_lt : r < j.val - i.val - 1 := by
      simp only [mid, List.length_take, List.length_drop] at hr; omega
    have hidx : i.val + 1 + r < U.length := by omega
    have hget : mid[r] = U[i.val + 1 + r]'hidx := by
      simp [mid, List.getElem_take, List.getElem_drop]
    rw [hget]
    exact hadj ⟨i.val + 1 + r, hidx⟩ (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
  have hsh : SyllableShuffleEquiv Γ (U[i.val] :: mid) (mid ++ [U[i.val]]) := by
    simpa using
      SyllableShuffleEquiv.cons_append_of_adj (U[i.val]'i.isLt) [] (by simpa using hmid_adj)
  have hsh_U : SyllableShuffleEquiv Γ U (pre ++ mid ++ [U[i.val], U[j.val]] ++ suf) := by
    conv_lhs => rw [hU_eq]
    simpa [List.append_assoc] using (hsh.append_right (U[j.val] :: suf)).append_left pre
  have hlt : syllableLength (evalSyllableWord Γ U) < U.length := by
    rw [hsh_U.evalSyllableWord_eq]
    simp only [evalSyllableWord_append, evalSyllableWord_cons, evalSyllableWord_nil, mul_one]
    have hev : Γ.raagGen (U[i.val]).1 ^ (U[i.val]).2.val *
        Γ.raagGen (U[j.val]).1 ^ (U[j.val]).2.val =
        Γ.raagGen (U[i.val]).1 ^ ((U[i.val]).2.val + (U[j.val]).2.val) := by
      rw [show (U[j.val]).1 = (U[i.val]).1 from hv.symm, ← zpow_add]
    rw [← mul_assoc _ (Γ.raagGen (U[i.val]).1 ^ _), mul_assoc (evalSyllableWord Γ pre * _), hev]
    by_cases hsum : (U[i.val]).2.val + (U[j.val]).2.val = 0
    · rw [hsum, zpow_zero, mul_one, ← evalSyllableWord_append, ← evalSyllableWord_append]
      have hle := syllableLength_evalSyllableWord_le (Γ := Γ) (pre ++ mid ++ suf)
      have hlen_sh := hsh_U.length_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_sh hle ⊢
      omega
    · let s' : Syllable V := ((U[i.val]).1, ⟨(U[i.val]).2.val + (U[j.val]).2.val, hsum⟩)
      have heq' : evalSyllableWord Γ pre * evalSyllableWord Γ mid *
          Γ.raagGen (U[i.val]).1 ^ ((U[i.val]).2.val + (U[j.val]).2.val) *
            evalSyllableWord Γ suf =
          evalSyllableWord Γ (pre ++ mid ++ [s'] ++ suf) := by
        simp [evalSyllableWord_append, evalSyllableWord_cons, s', mul_assoc]
      rw [heq']
      have hle := syllableLength_evalSyllableWord_le (Γ := Γ) (pre ++ mid ++ [s'] ++ suf)
      have hlen_sh := hsh_U.length_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_sh hle ⊢
      omega
  omega

private def revInvSyllable (s : Syllable V) : Syllable V :=
  (s.1, ⟨-s.2.val, neg_ne_zero.mpr s.2.property⟩)

private def revInvWord (W : List (Syllable V)) : List (Syllable V) :=
  W.reverse.map revInvSyllable

@[simp] private lemma revInvWord_append (W₁ W₂ : List (Syllable V)) :
    revInvWord (W₁ ++ W₂) = revInvWord W₂ ++ revInvWord W₁ := by
  simp [revInvWord]

@[simp] private lemma revInvWord_revInvWord (W : List (Syllable V)) :
    revInvWord (revInvWord W) = W := by
  simp only [revInvWord, List.map_reverse, List.reverse_reverse, List.map_map]
  exact List.map_id'' (fun ⟨_, _, _⟩ ↦ by ext <;> simp [revInvSyllable]) W

private lemma evalSyllableWord_revInvWord {Γ : SimpleGraph V} (W : List (Syllable V)) :
    evalSyllableWord Γ (revInvWord W) = (evalSyllableWord Γ W)⁻¹ := by
  induction W with
  | nil => simp [revInvWord]
  | cons s W ih =>
    rw [revInvWord, List.reverse_cons, List.map_append, List.map_singleton,
      evalSyllableWord_append, evalSyllableWord_singleton,
      show W.reverse.map revInvSyllable = revInvWord W from rfl, ih, evalSyllableWord_cons,
      revInvSyllable, zpow_neg, mul_inv_rev]

private lemma isReducedSyllableWord_revInvWord_iff {Γ : SimpleGraph V}
    {W : List (Syllable V)} :
    IsReducedSyllableWord Γ (revInvWord W) ↔ IsReducedSyllableWord Γ W := by
  have hdir : ∀ (U : List (Syllable V)), IsReducedSyllableWord Γ U →
      IsReducedSyllableWord Γ (revInvWord U) := fun U hU ↦ by
    have hlen : (revInvWord U).length = U.length := by simp [revInvWord]
    have hget : ∀ (k : ℕ) (hk : k < U.length),
        ((revInvWord U)[k]'(hlen ▸ hk)).1 = (U[U.length - 1 - k]'(by omega)).1 := fun k hk ↦ by
      simp [revInvWord, List.getElem_reverse, revInvSyllable]
    rw [isReducedSyllableWord_iff] at hU ⊢
    intro i j hij hv
    have hi : i.val < U.length := hlen ▸ i.isLt
    have hj : j.val < U.length := hlen ▸ j.isLt
    have h1 : ((revInvWord U)[i]).1 = (U[U.length - 1 - i.val]'(by omega)).1 := hget i.val hi
    have h2 : ((revInvWord U)[j]).1 = (U[U.length - 1 - j.val]'(by omega)).1 := hget j.val hj
    rw [h1, h2] at hv
    obtain ⟨k, hik, hkj, hna⟩ := hU ⟨U.length - 1 - j.val, by omega⟩
      ⟨U.length - 1 - i.val, by omega⟩
      (by change U.length - 1 - j.val < U.length - 1 - i.val; omega)
      hv.symm
    refine ⟨⟨U.length - 1 - k.val, by rw [hlen]; omega⟩,
      by change i.val < U.length - 1 - k.val; change k.val < U.length - 1 - i.val at hkj; omega,
      by
        change U.length - 1 - k.val < j.val
        change U.length - 1 - j.val < k.val at hik
        omega, ?_⟩
    have hk_eq :
        ((revInvWord U)[(⟨U.length - 1 - k.val, by rw [hlen]; omega⟩ :
          Fin (revInvWord U).length)]).1 = (U[k.val]).1 := by
      have h1' := hget (U.length - 1 - k.val) (by omega)
      have hsub : U.length - 1 - (U.length - 1 - k.val) = k.val := by omega
      simpa [hsub] using h1'
    change ¬Γ.Adj ((revInvWord U)[i]).1
      ((revInvWord U)[(⟨U.length - 1 - k.val, by rw [hlen]; omega⟩ : Fin (revInvWord U).length)]).1
    rw [hk_eq, h1]
    exact fun hadj ↦ hna (by simpa [hv] using hadj)
  refine ⟨fun h ↦ ?_, hdir W⟩
  simpa [revInvWord_revInvWord] using hdir (revInvWord W) h

private lemma revInvWord_replicate (n : ℕ) (W : List (Syllable V)) :
    revInvWord (List.replicate n W).flatten = (List.replicate n (revInvWord W)).flatten := by
  induction n with
  | zero => simp [revInvWord]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, revInvWord_append, ih,
      List.replicate_succ', List.flatten_append, List.flatten_singleton]

private lemma replicate_mul_flatten {α : Type*} (a b : ℕ) (W : List α) :
    (List.replicate (a * b) W).flatten =
      (List.replicate a (List.replicate b W).flatten).flatten := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, add_comm, List.replicate_add, List.flatten_append,
      List.replicate_succ, List.flatten_cons, ih]

private lemma evalSyllableWord_replicate {Γ : SimpleGraph V} (n : ℕ) (W : List (Syllable V)) :
    evalSyllableWord Γ (List.replicate n W).flatten = evalSyllableWord Γ W ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, pow_succ']

private lemma raag_induction_on {Γ : SimpleGraph V} {H : Subgroup Γ.RightAngledArtinGroup}
    (hgen : ∀ v : V, Γ.raagGen v ∈ H) (g : Γ.RightAngledArtinGroup) : g ∈ H := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
  clear hW
  induction W with
  | nil => rw [evalSyllableWord_nil]; exact H.one_mem
  | cons s W ih =>
    rw [evalSyllableWord_cons]
    exact H.mul_mem (H.zpow_mem (hgen s.1) _) ih

private lemma raag_hom_ext {Γ : SimpleGraph V} {H : Type*} [Group H]
    {f₁ f₂ : Γ.RightAngledArtinGroup →* H} (hgen : ∀ v : V, f₁ (Γ.raagGen v) = f₂ (Γ.raagGen v))
    (g : Γ.RightAngledArtinGroup) : f₁ g = f₂ g := by
  let K : Subgroup Γ.RightAngledArtinGroup :=
    { carrier := {x | f₁ x = f₂ x}
      mul_mem' := fun {x y} hx hy ↦ by
        change f₁ (x * y) = f₂ (x * y)
        rw [map_mul, show f₁ x = f₂ x from hx, show f₁ y = f₂ y from hy, map_mul]
      one_mem' := by change f₁ 1 = f₂ 1; rw [map_one, map_one]
      inv_mem' := fun {x} hx ↦ by
        change f₁ x⁻¹ = f₂ x⁻¹
        rw [map_inv, show f₁ x = f₂ x from hx, map_inv] }
  exact raag_induction_on (H := K) hgen g

private lemma single_vertex_word_eq_raagGen_zpow {Γ : SimpleGraph V} {v : V}
    {W : List (Syllable V)} (hW : IsReducedSyllableWord Γ W)
    (hne : W ≠ []) (hv : ∀ s ∈ W, s.1 = v) :
    ∃ m : ℤ, m ≠ 0 ∧ evalSyllableWord Γ W = Γ.raagGen v ^ m := by
  rcases W with _ | ⟨s, W'⟩
  · exact (hne rfl).elim
  · rcases W' with _ | ⟨t, W''⟩
    · have hsv : s.1 = v := hv s List.mem_cons_self
      exact ⟨s.2.val, s.2.property, by simp [evalSyllableWord_cons, hsv]⟩
    · exfalso
      rw [isReducedSyllableWord_iff] at hW
      have hs : s.1 = v := hv s List.mem_cons_self
      have ht : t.1 = v := hv t (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨k, hk0, hk1, _⟩ :=
        hW ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.mk_lt_mk.mpr (by decide)) (by simp [hs, ht])
      change 0 < k.val at hk0
      change k.val < 1 at hk1
      omega

/-- Key single-block commutation lemma: if `b` is cyclically reduced, a root element, and
`Γᶜ[supp(b)]` is connected, then any element `c` supported in `supp(b)` that commutes with a
nonzero power `b ^ t` (`t ≠ 0`) lies in `Subgroup.zpowers b`. -/
private lemma mem_zpowers_of_commute_zpow {Γ : SimpleGraph V} {b c : Γ.RightAngledArtinGroup}
    {t : ℤ} (hb_cyc : IsCyclicallyReduced Γ b) (hb_root : IsRootElement Γ b)
    (hb_conn : ((Γᶜ).induce (support b : Set V)).Connected)
    (hc_supp : (support c : Set V) ⊆ support b)
    (hcomm : Commute c (b ^ t)) (ht : t ≠ 0) :
    c ∈ Subgroup.zpowers b := by
  have hwlog : ∀ (b₀ : Γ.RightAngledArtinGroup) (t₀ : ℕ), 1 ≤ t₀ →
      IsCyclicallyReduced Γ b₀ → IsRootElement Γ b₀ →
      ((Γᶜ).induce (support b₀ : Set V)).Connected →
      (support c : Set V) ⊆ support b₀ →
      Commute c (b₀ ^ t₀) → c ∈ Subgroup.zpowers b₀ := by
    intro b₀ t₀ ht₀ hb₀_cyc hb₀_root hb₀_conn hc₀_supp hcomm₀
    by_cases hcard0 : (support b₀).card = 0
    · have hbe : support b₀ = ∅ := Finset.card_eq_zero.mp hcard0
      have hce : support c = ∅ :=
        Finset.coe_eq_empty.mp (Set.eq_empty_of_subset (by simpa [hbe] using hc₀_supp) rfl)
      rw [support_eq_empty_iff.mp hce]
      exact Subgroup.one_mem _
    by_cases hcard1 : (support b₀).card = 1
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨Wb, hWb, rfl⟩ := isCyclicallyReduced_iff.mp hb₀_cyc
      have hWb_ne : Wb ≠ [] := fun h0 ↦ hb₀_root.ne_one (by simp [h0])
      obtain ⟨m, hm0, hbm⟩ := single_vertex_word_eq_raagGen_zpow hWb.isReducedSyllableWord hWb_ne
        fun s hs ↦ by
          have : s.1 ∈ support (evalSyllableWord Γ Wb) :=
            (mem_support_evalSyllableWord_of_isReducedSyllableWord hWb.isReducedSyllableWord).mpr
              ⟨s, hs, rfl⟩
          simpa [hv] using this
      have hc₀_v : (support c : Set V) ⊆ ({v} : Set V) := by
        simpa [hv] using hc₀_supp
      obtain ⟨x, hx⟩ := mem_parabolicSubgroup_def.mp
        (mem_parabolicSubgroup_iff_support_subset.mpr hc₀_v)
      rw [← hx]
      obtain rfl | rfl := hb₀_root.zpow_eq_one_or_neg_one hbm
      · rw [hbm, zpow_one]
        exact raag_induction_on (H := (Subgroup.zpowers (Γ.raagGen v)).comap (induceHom Γ {v}))
          (fun ⟨w, hw⟩ ↦ by
            rcases Set.mem_singleton_iff.mp hw with rfl
            change (induceHom Γ {w}) ((induce {w} Γ).raagGen ⟨w, hw⟩) ∈
              Subgroup.zpowers (Γ.raagGen w)
            rw [induceHom_raagGen]; exact Subgroup.mem_zpowers _) x
      · rw [hbm, zpow_neg_one, Subgroup.zpowers_inv]
        exact raag_induction_on (H := (Subgroup.zpowers (Γ.raagGen v)).comap (induceHom Γ {v}))
          (fun ⟨w, hw⟩ ↦ by
            rcases Set.mem_singleton_iff.mp hw with rfl
            change (induceHom Γ {w}) ((induce {w} Γ).raagGen ⟨w, hw⟩) ∈
              Subgroup.zpowers (Γ.raagGen w)
            rw [induceHom_raagGen]; exact Subgroup.mem_zpowers _) x
    · have hcard2 : 2 ≤ (support b₀).card := by omega
      obtain ⟨Wb, hWb, rfl⟩ := isCyclicallyReduced_iff.mp hb₀_cyc
      obtain ⟨Wc, hWc, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq c
      have hWb_ne : Wb ≠ [] := fun h0 ↦ hb₀_root.ne_one (by simp [h0])
      have hWb_pow : ∀ m : ℕ, IsReducedSyllableWord Γ (List.replicate m Wb).flatten := by
        intro m
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · refine isReducedSyllableWord_of_syllableLength_eq ?_
          rw [evalSyllableWord_replicate,
            hb₀_cyc.syllableLength_pow hb₀_conn hcard2 (Nat.one_le_iff_ne_zero.mpr hm0),
            syllableLength_evalSyllableWord_of_isReducedSyllableWord hWb.isReducedSyllableWord]
          simp
      have hWc_sub : ∀ s ∈ Wc, ∃ w ∈ Wb, w.1 = s.1 := fun s hs ↦ by
        have hs_c : s.1 ∈ support (evalSyllableWord Γ Wc) :=
          (mem_support_evalSyllableWord_of_isReducedSyllableWord hWc).mpr ⟨s, hs, rfl⟩
        exact (mem_support_evalSyllableWord_of_isReducedSyllableWord hWb.isReducedSyllableWord).mp
          (Finset.mem_coe.mp (hc₀_supp hs_c))
      let L := Wc.length
      let N := t₀ * (L + 1)
      have hLN : L ≤ N := Nat.le_trans (Nat.le_succ L) (Nat.le_mul_of_pos_left (L + 1) ht₀)
      obtain ⟨A', hA'_red, heval_A', hsub_A'⟩ :=
        reduce_left_mul_pow hWb_pow (t := (N - L) + t₀) Wc hWc_sub
      let A := A' ++ (List.replicate (N - L) Wb).flatten
      have hA_red_full : IsReducedSyllableWord Γ (A ++ (List.replicate t₀ Wb).flatten) := by
        rw [show A ++ (List.replicate t₀ Wb).flatten =
            A' ++ (List.replicate ((N - L) + t₀) Wb).flatten by
          rw [List.append_assoc, ← List.flatten_append, ← List.replicate_add]]
        exact hA'_red
      have heval_A : evalSyllableWord Γ A =
          evalSyllableWord Γ Wc * evalSyllableWord Γ Wb ^ N := by
        simp only [A, evalSyllableWord_append, evalSyllableWord_replicate, heval_A']
        rw [mul_assoc, ← pow_add, show Wc.length + (N - L) = N by dsimp [L]; omega]
      have hA_sub : ∀ a ∈ A, ∃ w ∈ Wb, a.1 = w.1 := fun a ha ↦ by
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hsub_A' a ha1
        · obtain ⟨U, hU, haU⟩ := List.mem_flatten.mp ha2
          rw [(List.mem_replicate.mp hU).2] at haU
          exact ⟨a, haU, rfl⟩
      have hWb_rev_pow : ∀ m : ℕ,
          IsReducedSyllableWord Γ (List.replicate m (revInvWord Wb)).flatten := fun m ↦ by
        rw [← revInvWord_replicate, isReducedSyllableWord_revInvWord_iff]
        exact hWb_pow m
      have hWc_rev_sub : ∀ s ∈ revInvWord Wc, ∃ w ∈ revInvWord Wb, w.1 = s.1 := fun s hs ↦ by
        obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
        obtain ⟨w, hw, hws⟩ := hWc_sub s₀ (List.mem_reverse.mp hs₀)
        exact ⟨revInvSyllable w, List.mem_map.mpr ⟨w, List.mem_reverse.mpr hw, rfl⟩, hws⟩
      obtain ⟨B', hB'_red, heval_B', _⟩ :=
        reduce_left_mul_pow hWb_rev_pow (t := (N - L) + t₀) (revInvWord Wc) hWc_rev_sub
      let B := (List.replicate (N - L) Wb).flatten ++ revInvWord B'
      have hB_red_full : IsReducedSyllableWord Γ ((List.replicate t₀ Wb).flatten ++ B) := by
        rw [← isReducedSyllableWord_revInvWord_iff]
        have hrev : revInvWord ((List.replicate t₀ Wb).flatten ++ B) =
            B' ++ (List.replicate ((N - L) + t₀) (revInvWord Wb)).flatten := by
          dsimp only [B]
          rw [revInvWord_append, revInvWord_append, revInvWord_revInvWord,
            revInvWord_replicate, revInvWord_replicate, List.append_assoc,
            ← List.flatten_append, ← List.replicate_add]
        rwa [hrev]
      have heval_B : evalSyllableWord Γ B =
          evalSyllableWord Γ Wb ^ N * evalSyllableWord Γ Wc := by
        have hB'_inv : evalSyllableWord Γ (revInvWord B') =
            evalSyllableWord Γ Wb ^ L * evalSyllableWord Γ Wc := by
          rw [evalSyllableWord_revInvWord, heval_B', evalSyllableWord_revInvWord,
            evalSyllableWord_revInvWord, show (revInvWord Wc).length = L by simp [revInvWord, L],
            mul_inv_rev, ← inv_pow, inv_inv, inv_inv]
        simp only [B, evalSyllableWord_append, evalSyllableWord_replicate, hB'_inv, ← mul_assoc,
          ← pow_add, show (N - L) + L = N by omega]
      have hcomm_N : Commute (evalSyllableWord Γ Wc) (evalSyllableWord Γ Wb ^ N) := by
        simpa [N, pow_mul] using hcomm₀.pow_right (L + 1)
      have hsh_AB : SyllableShuffleEquiv Γ A B :=
        (evalSyllableWord_eq_evalSyllableWord_iff (hA_red_full.of_prefix ⟨_, rfl⟩)
          (hB_red_full.of_suffix ⟨_, rfl⟩)).mp (heval_A.trans (hcomm_N.eq.trans heval_B.symm))
      have hWA_red : IsReducedSyllableWord Γ ((List.replicate t₀ Wb).flatten ++ A) :=
        ((hsh_AB.append_left _).isReducedSyllableWord_iff).mpr hB_red_full
      have hsh_comm : SyllableShuffleEquiv Γ
          (A ++ (List.replicate t₀ Wb).flatten) ((List.replicate t₀ Wb).flatten ++ A) := by
        refine (evalSyllableWord_eq_evalSyllableWord_iff hA_red_full hWA_red).mp ?_
        simp only [evalSyllableWord_append, evalSyllableWord_replicate, heval_A]
        rw [mul_assoc, ← pow_add, add_comm N t₀, pow_add, ← mul_assoc, hcomm₀.eq, mul_assoc]
      rcases eq_or_ne A [] with hA_eq | hA_ne
      · rw [hA_eq, evalSyllableWord_nil] at heval_A
        have hc_eq : evalSyllableWord Γ Wc = evalSyllableWord Γ Wb ^ (-(N : ℤ)) := by
          have := congrArg (· * (evalSyllableWord Γ Wb ^ N)⁻¹) heval_A.symm
          simpa [mul_assoc, zpow_neg] using this
        rw [hc_eq]
        exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
      · have hWbt_ne : (List.replicate t₀ Wb).flatten ≠ [] := by
          obtain ⟨t₀', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₀ ≠ 0)
          simp [List.replicate_succ, hWb_ne]
        have hsupp_AW : {v : V | ∃ s ∈ A ++ (List.replicate t₀ Wb).flatten, s.1 = v} =
            (support (evalSyllableWord Γ Wb) : Set V) := by
          ext v
          simp only [Set.mem_ofPred_eq, List.mem_append, Finset.mem_coe,
            mem_support_evalSyllableWord_of_isReducedSyllableWord hWb.isReducedSyllableWord]
          refine ⟨?_, fun ⟨w, hw, hwv⟩ ↦ ⟨w, Or.inr ?_, hwv⟩⟩
          · rintro ⟨s, hs | hs, rfl⟩
            · obtain ⟨w, hw, hsw⟩ := hA_sub s hs
              exact ⟨w, hw, hsw.symm⟩
            · obtain ⟨U, hU, hsU⟩ := List.mem_flatten.mp hs
              rw [(List.mem_replicate.mp hU).2] at hsU
              exact ⟨s, hsU, rfl⟩
          · obtain ⟨t₀', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₀ ≠ 0)
            exact List.mem_flatten.mpr ⟨Wb, List.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩, hw⟩
        obtain ⟨Z, a, k, hZ_ne, ha1, hk1, hAZ, hWtZ⟩ :=
          SyllableShuffleEquiv.duboc_comm_of_connected
            (A.length + (List.replicate t₀ Wb).flatten.length)
            A (List.replicate t₀ Wb).flatten le_rfl hA_ne hWbt_ne (hsupp_AW ▸ hb₀_conn) hsh_comm
        let d := Nat.gcd t₀ k
        have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left k ht₀
        let t' := t₀ / d
        let k' := k / d
        have ht'_pos : 1 ≤ t' := Nat.div_pos (Nat.le_of_dvd ht₀ (Nat.gcd_dvd_left t₀ k)) hd1
        have hk'_pos : 1 ≤ k' := Nat.div_pos (Nat.le_of_dvd hk1 (Nat.gcd_dvd_right t₀ k)) hd1
        have htd : d * t' = t₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left t₀ k)
        have hkd : d * k' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right t₀ k)
        have hrep_eq : SyllableShuffleEquiv Γ
            (List.replicate d (List.replicate t' Wb).flatten).flatten
            (List.replicate d (List.replicate k' Z).flatten).flatten := by
          rwa [← replicate_mul_flatten, ← replicate_mul_flatten, htd, hkd]
        have hsh_red : SyllableShuffleEquiv Γ
            (List.replicate t' Wb).flatten (List.replicate k' Z).flatten :=
          SyllableShuffleEquiv.eq_of_replicate_eq hd1 hrep_eq
        have hcomm_WZ : Commute (evalSyllableWord Γ Wb) (evalSyllableWord Γ Z) := by
          have h1 := SyllableShuffleEquiv.comm_of_pow_eq ht'_pos hk'_pos hsh_red
          simpa [Commute, SemiconjBy, evalSyllableWord_append] using h1.evalSyllableWord_eq
        have hcop : Nat.Coprime t' k' := Nat.coprime_div_gcd_div_gcd hd1
        have hbez : (t' : ℤ) * Nat.gcdA t' k' + (k' : ℤ) * Nat.gcdB t' k' = 1 := by
          simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab t' k').symm
        have hpow_eq : evalSyllableWord Γ Wb ^ (t' : ℤ) = evalSyllableWord Γ Z ^ (k' : ℤ) := by
          simpa [evalSyllableWord_replicate] using hsh_red.evalSyllableWord_eq
        let rootC := evalSyllableWord Γ Wb ^ Nat.gcdB t' k' *
          evalSyllableWord Γ Z ^ Nat.gcdA t' k'
        have hroot_eq : evalSyllableWord Γ Wb = rootC ^ (k' : ℤ) := by
          have hc1 : Commute (evalSyllableWord Γ Wb ^ Nat.gcdB t' k')
              (evalSyllableWord Γ Z ^ Nat.gcdA t' k') := hcomm_WZ.zpow_zpow _ _
          calc evalSyllableWord Γ Wb
              = evalSyllableWord Γ Wb ^
                  ((t' : ℤ) * Nat.gcdA t' k' + (k' : ℤ) * Nat.gcdB t' k') := by
                  rw [hbez, zpow_one]
            _ = evalSyllableWord Γ Wb ^ ((k' : ℤ) * Nat.gcdB t' k') *
                  evalSyllableWord Γ Wb ^ ((t' : ℤ) * Nat.gcdA t' k') := by
                  rw [add_comm, zpow_add]
            _ = (evalSyllableWord Γ Wb ^ Nat.gcdB t' k') ^ (k' : ℤ) *
                  ((evalSyllableWord Γ Wb ^ (t' : ℤ)) ^ Nat.gcdA t' k') := by
                  rw [mul_comm (k' : ℤ), zpow_mul, zpow_mul]
            _ = (evalSyllableWord Γ Wb ^ Nat.gcdB t' k') ^ (k' : ℤ) *
                  (evalSyllableWord Γ Z ^ Nat.gcdA t' k') ^ (k' : ℤ) := by
                  rw [hpow_eq]
                  congr 1
                  rw [← zpow_mul, ← zpow_mul, mul_comm]
            _ = rootC ^ (k' : ℤ) := (hc1.mul_zpow _).symm
        have hk'1 : k' = 1 := by
          have := hb₀_root.zpow_eq_one_or_neg_one hroot_eq
          omega
        have hsh_Z : SyllableShuffleEquiv Γ (List.replicate t' Wb).flatten Z := by
          simpa [hk'1] using hsh_red
        have hsh_A : SyllableShuffleEquiv Γ A (List.replicate (a * t') Wb).flatten := by
          rw [replicate_mul_flatten]
          refine hAZ.trans ?_
          have hrep_Z : ∀ m : ℕ, SyllableShuffleEquiv Γ
              (List.replicate m Z).flatten
              (List.replicate m (List.replicate t' Wb).flatten).flatten := by
            intro m
            induction m with
            | zero => simpa using SyllableShuffleEquiv.refl (Γ := Γ) []
            | succ m ihm =>
              simp only [List.replicate_succ, List.flatten_cons]
              exact hsh_Z.symm.append ihm
          exact hrep_Z a
        have hc_eq : evalSyllableWord Γ Wc =
            evalSyllableWord Γ Wb ^ ((a * t' : ℤ) - (N : ℤ)) := by
          have h1 := heval_A.symm.trans hsh_A.evalSyllableWord_eq
          rw [evalSyllableWord_replicate] at h1
          have h2 := congrArg (· * (evalSyllableWord Γ Wb ^ N)⁻¹) h1
          simp only [mul_assoc, mul_inv_cancel, mul_one] at h2
          rw [h2, ← Nat.cast_mul, sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
        rw [hc_eq]
        exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  by_cases hpos : 0 < t
  · have ht1 : 1 ≤ t.natAbs := Int.natAbs_pos.mpr ht
    have hcomm' : Commute c (b ^ t.natAbs) := by
      simpa [← zpow_natCast, Int.natAbs_of_nonneg hpos.le] using hcomm
    exact hwlog b t.natAbs ht1 hb_cyc hb_root hb_conn hc_supp hcomm'
  · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht
    have ht1 : 1 ≤ t.natAbs := Int.natAbs_pos.mpr ht
    have hpow_inv : b⁻¹ ^ t.natAbs = b ^ t := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, Int.ofNat_natAbs_of_nonpos hneg.le, neg_neg]
    have hb_inv_cyc : IsCyclicallyReduced Γ b⁻¹ := by
      simpa using hb_cyc.zpow (-1)
    have hb_inv_conn : ((Γᶜ).induce (support b⁻¹ : Set V)).Connected := by
      rw [support_inv]; exact hb_conn
    have hc_inv_supp : (support c : Set V) ⊆ support b⁻¹ := by
      rw [support_inv]; exact hc_supp
    have hc' := hwlog b⁻¹ t.natAbs ht1 hb_inv_cyc hb_root.inv hb_inv_conn hc_inv_supp
      (hpow_inv ▸ hcomm)
    simpa [Subgroup.zpowers_inv] using hc'

private lemma prod_map_eq_ite {G : Type*} [Monoid G] {α : Type*} [DecidableEq α]
    (f : α → G) (i : α) :
    ∀ L : List α, L.Nodup → (∀ j ∈ L, j ≠ i → f j = 1) →
      (L.map f).prod = if i ∈ L then f i else 1
  | [], _, _ => by simp
  | a :: L, hnd, h1 => by
    obtain ⟨haL, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := prod_map_eq_ite f i L hnd' fun j hj hji ↦ h1 j (List.mem_cons_of_mem _ hj) hji
    by_cases hai : a = i
    · subst hai
      simp only [List.map_cons, List.prod_cons, ih, haL, ↓reduceIte, mul_one, List.mem_cons,
        true_or]
    · have ha1 : f a = 1 := h1 a List.mem_cons_self hai
      rw [List.map_cons, List.prod_cons, ha1, one_mul, ih]
      by_cases hiL : i ∈ L
      · simp [hiL]
      · simp [hiL, Ne.symm hai]

private def centralizerProdHom {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    {ℓ : ℕ} {b : Fin ℓ → Γ.RightAngledArtinGroup} {t : Fin ℓ → ℤ}
    (hb_supp : (⋃ i : Fin ℓ, (support (b i) : Set V)) = (support g : Set V))
    (hb_comm : ∀ i j, Commute (b i) (b j))
    (hg_eq : g = ((List.finRange ℓ).map (fun i ↦ b i ^ t i)).prod) :
    (Fin ℓ → Multiplicative ℤ) × (Γ.induce (centralizerVerts Γ g)).RightAngledArtinGroup →*
      Subgroup.centralizer {g} :=
  have hbi_comm_g : ∀ i, Commute (b i) g := fun i ↦ by
    rw [hg_eq]
    refine Commute.list_prod_right _ _ fun x hx ↦ ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact (hb_comm i j).zpow_right _
  have hz_comm_g : ∀ z : (Γ.induce (centralizerVerts Γ g)).RightAngledArtinGroup,
      Commute (induceHom Γ (centralizerVerts Γ g) z) g := fun z ↦
    commute_of_support_adj fun u hu v hv ↦ by
      have hu' : u ∈ centralizerVerts Γ g :=
        mem_parabolicSubgroup_iff_support_subset.mp (mem_parabolicSubgroup_def.mpr ⟨z, rfl⟩) hu
      exact (hu' v hv).symm
  { toFun := fun ⟨m, z⟩ ↦
      ⟨((List.finRange ℓ).map (fun i ↦ b i ^ Multiplicative.toAdd (m i))).prod *
          induceHom Γ (centralizerVerts Γ g) z,
        Subgroup.mem_centralizer_iff.mpr fun g' hg' ↦ by
          rcases Set.mem_singleton_iff.mp hg' with rfl
          refine (Commute.mul_left ?_ (hz_comm_g z)).symm
          exact Commute.list_prod_left _ _ fun x hx ↦ by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
            exact (hbi_comm_g i).zpow_left _⟩
    map_one' := by
      ext; simp
    map_mul' := fun ⟨m₁, z₁⟩ ⟨m₂, z₂⟩ ↦ by
      ext
      simp only [Pi.mul_apply, toAdd_mul, map_mul, Subgroup.coe_mul]
      have hcomm_b_z : ∀ (m : Fin ℓ → ℤ)
          (z : (Γ.induce (centralizerVerts Γ g)).RightAngledArtinGroup),
          Commute ((List.finRange ℓ).map (fun i ↦ b i ^ m i)).prod
            (induceHom Γ (centralizerVerts Γ g) z) := fun m z ↦ by
        refine Commute.list_prod_left _ _ fun x hx ↦ ?_
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        refine Commute.zpow_left ?_ _
        refine commute_of_support_adj fun u hu v hv ↦ ?_
        have hu_g : u ∈ support g := by
          change u ∈ (support g : Set V)
          rw [← hb_supp, Set.mem_iUnion]
          exact ⟨i, hu⟩
        have hv_Z : v ∈ centralizerVerts Γ g :=
          mem_parabolicSubgroup_iff_support_subset.mp (mem_parabolicSubgroup_def.mpr ⟨z, rfl⟩) hv
        exact hv_Z u hu_g
      rw [prod_list_commute_pow hb_comm]
      calc ((List.finRange ℓ).map (fun i ↦ b i ^ (Multiplicative.toAdd (m₁ i)))).prod *
            ((List.finRange ℓ).map (fun i ↦ b i ^ (Multiplicative.toAdd (m₂ i)))).prod *
            (induceHom Γ (centralizerVerts Γ g) z₁ * induceHom Γ (centralizerVerts Γ g) z₂)
          = ((List.finRange ℓ).map (fun i ↦ b i ^ (Multiplicative.toAdd (m₁ i)))).prod *
              (((List.finRange ℓ).map (fun i ↦ b i ^ (Multiplicative.toAdd (m₂ i)))).prod *
                induceHom Γ (centralizerVerts Γ g) z₁) *
              induceHom Γ (centralizerVerts Γ g) z₂ := by simp only [mul_assoc]
        _ = ((List.finRange ℓ).map (fun i ↦ b i ^ (Multiplicative.toAdd (m₁ i)))).prod *
              (induceHom Γ (centralizerVerts Γ g) z₁ *
                ((List.finRange ℓ).map (fun i ↦ b i ^ (Multiplicative.toAdd (m₂ i)))).prod) *
              induceHom Γ (centralizerVerts Γ g) z₂ := by rw [(hcomm_b_z _ z₁).eq]
        _ = (((List.finRange ℓ).map (fun i ↦ b i ^ (Multiplicative.toAdd (m₁ i)))).prod *
              induceHom Γ (centralizerVerts Γ g) z₁) *
              (((List.finRange ℓ).map (fun i ↦ b i ^ (Multiplicative.toAdd (m₂ i)))).prod *
                induceHom Γ (centralizerVerts Γ g) z₂) := by simp only [mul_assoc] }

private lemma centralizerProdHom_bijective {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsCyclicallyReduced Γ g) {ℓ : ℕ} {b : Fin ℓ → Γ.RightAngledArtinGroup}
    {t : Fin ℓ → ℤ} (ht : ∀ i, t i ≠ 0)
    (hb_root : ∀ i, IsRootElement Γ (b i))
    (hb_conn : ∀ i, ((Γᶜ).induce (support (b i) : Set V)).Connected)
    (hb_disj : ∀ i j, i ≠ j → Disjoint (support (b i)) (support (b j)))
    (hb_supp : (⋃ i : Fin ℓ, (support (b i) : Set V)) = (support g : Set V))
    (hb_adj : ∀ i j, i ≠ j → ∀ u ∈ support (b i), ∀ v ∈ support (b j), Γ.Adj u v)
    (hb_comm : ∀ i j, Commute (b i) (b j))
    (hg_eq : g = ((List.finRange ℓ).map (fun i ↦ b i ^ t i)).prod) :
    Function.Bijective (centralizerProdHom hb_supp hb_comm hg_eq) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    rintro ⟨m, z⟩ hmz
    have hval : ((List.finRange ℓ).map (fun i ↦ b i ^ Multiplicative.toAdd (m i))).prod *
        induceHom Γ (centralizerVerts Γ g) z = 1 := congrArg Subtype.val hmz
    have hz_ret : retractHom Γ (centralizerVerts Γ g)
        (((List.finRange ℓ).map (fun i ↦ b i ^ Multiplicative.toAdd (m i))).prod *
          induceHom Γ (centralizerVerts Γ g) z) = 1 := by
      rw [hval, map_one]
    have hb_disj_Z : ∀ i, Disjoint (support (b i) : Set V) (centralizerVerts Γ g) := fun i ↦
      (disjoint_support_centralizerVerts g).mono_left
        (hb_supp ▸ Set.subset_iUnion (fun j ↦ (support (b j) : Set V)) i)
    have hprod_Z : retractHom Γ (centralizerVerts Γ g)
        ((List.finRange ℓ).map (fun i ↦ b i ^ Multiplicative.toAdd (m i))).prod = 1 := by
      rw [map_list_prod]
      apply List.prod_eq_one
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      rw [map_zpow, retractHom_eq_one_of_disjoint (hb_disj_Z i), one_zpow]
    rw [map_mul, hprod_Z, one_mul, retractHom_induceHom_apply] at hz_ret
    subst hz_ret
    rw [map_one, mul_one] at hval
    have hm_zero : ∀ i, m i = 1 := fun i ↦ by
      have hret_i : retractHom Γ (support (b i) : Set V)
          ((List.finRange ℓ).map (fun j ↦ b j ^ Multiplicative.toAdd (m j))).prod = 1 := by
        rw [hval, map_one]
      rw [map_list_prod, List.map_map] at hret_i
      change (List.map (fun j ↦ retractHom Γ (support (b i) : Set V)
          (b j ^ Multiplicative.toAdd (m j))) (List.finRange ℓ)).prod = 1 at hret_i
      have hprod_i := prod_map_eq_ite
        (fun j ↦ retractHom Γ (support (b i) : Set V) (b j ^ Multiplicative.toAdd (m j)))
        i (List.finRange ℓ) (List.nodup_finRange ℓ) fun j _ hji ↦ by
          rw [map_zpow, retractHom_eq_one_of_disjoint (Finset.disjoint_coe.mpr (hb_disj j i hji)),
            one_zpow]
      simp only [List.mem_finRange, ↓reduceIte] at hprod_i
      rw [hprod_i, map_zpow] at hret_i
      have hne_ret : retractHom Γ (support (b i) : Set V) (b i) ≠ 1 := fun h1 ↦
        (hb_root i).ne_one (eq_one_of_retractHom_eq_one Set.Subset.rfl h1)
      have hm0 : Multiplicative.toAdd (m i) = 0 :=
        (IsMulTorsionFree.zpow_eq_one_iff_right hne_ret).mp hret_i
      exact Multiplicative.toAdd.injective hm0
    exact Prod.ext (funext hm_zero) rfl
  · rintro ⟨h, hh⟩
    have hh_comm : Commute h g := (Subgroup.mem_centralizer_iff.mp hh g rfl).symm
    have hconj : h⁻¹ * g * h = g := calc
      h⁻¹ * g * h = h⁻¹ * (g * h) := mul_assoc _ _ _
      _ = h⁻¹ * (h * g) := by rw [hh_comm.eq]
      _ = g := inv_mul_cancel_left h g
    have hle : syllableLength (h⁻¹ * g * h) ≤ syllableLength g := by rw [hconj]
    obtain ⟨c, z₀, hc_supp, hz_supp, rfl⟩ := hg.conj_decomp_of_syllableLength_le hle
    change z₀ ∈ parabolicSubgroup Γ (centralizerVerts Γ g) at hz_supp
    obtain ⟨z, rfl⟩ := mem_parabolicSubgroup_def.mp hz_supp
    have hc_comm : Commute c g := by
      have hz_comm : Commute (induceHom Γ (centralizerVerts Γ g) z) g :=
        commute_of_support_adj fun u hu v hv ↦
          ((mem_parabolicSubgroup_iff_support_subset.mp (mem_parabolicSubgroup_def.mpr ⟨z, rfl⟩)
            hu) v hv).symm
      rw [Commute, SemiconjBy] at hh_comm hz_comm ⊢
      have := calc c * g * induceHom Γ (centralizerVerts Γ g) z
          = c * (g * induceHom Γ (centralizerVerts Γ g) z) := by simp only [mul_assoc]
        _ = c * (induceHom Γ (centralizerVerts Γ g) z * g) := by rw [hz_comm.symm]
        _ = c * induceHom Γ (centralizerVerts Γ g) z * g := by simp only [mul_assoc]
        _ = g * (c * induceHom Γ (centralizerVerts Γ g) z) := hh_comm
        _ = g * c * induceHom Γ (centralizerVerts Γ g) z := by simp only [mul_assoc]
      exact mul_right_cancel this
    have hc_in_supp : (support c : Set V) ⊆ support g :=
      mem_parabolicSubgroup_iff_support_subset.mp hc_supp
    let ci : Fin ℓ → Γ.RightAngledArtinGroup := fun i ↦
      induceHom Γ (support (b i) : Set V) (retractHom Γ (support (b i) : Set V) c)
    have hci_supp : ∀ i, (support (ci i) : Set V) ⊆ support (b i) := fun i ↦
      mem_parabolicSubgroup_iff_support_subset.mp (mem_parabolicSubgroup_def.mpr ⟨_, rfl⟩)
    have hfilt_para : ∀ (U : Set V) (Q : Syllable V → Bool)
        (hQ : ∀ s, Q s = true → s.1 ∈ U) (L : List (Syllable V)),
        evalSyllableWord Γ (L.filter Q) ∈ parabolicSubgroup Γ U := by
      intro U Q hQ L
      induction L with
      | nil => simp
      | cons s L ih =>
        cases hs : Q s
        · simp only [List.filter_cons, hs, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · simp only [List.filter_cons, hs, ↓reduceIte, evalSyllableWord_cons]
          exact Subgroup.mul_mem _
            (Subgroup.zpow_mem _ (raagGen_mem_parabolicSubgroup_iff.mpr (hQ s hs)) _) ih
    let P : Fin ℓ → Syllable V → Bool := fun i s ↦ decide (s.1 ∈ support (b i))
    have hc_eq_prod : c = ((List.finRange ℓ).map ci).prod := by
      have hc_in_all : (support c : Set V) ⊆ (⋃ i : Fin ℓ, (support (b i) : Set V)) :=
        hb_supp.symm ▸ hc_in_supp
      obtain ⟨Wc, hWc, hWc_eq⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq c
      rw [← hWc_eq] at hc_in_all ⊢
      have hsh_c := SyllableShuffleEquiv.filter_list P
        (fun i j hij s t hsi htj ↦ hb_adj i j hij s.1 (by simpa [P] using hsi) t.1
          (by simpa [P] using htj))
        Wc (List.finRange ℓ) (List.nodup_finRange ℓ)
      have hWc_filt : Wc.filter (fun s ↦ (List.finRange ℓ).any (fun i ↦ P i s)) = Wc := by
        rw [List.filter_eq_self]
        intro s hs
        have hmem : s.1 ∈ support (evalSyllableWord Γ Wc) :=
          (mem_support_evalSyllableWord_of_isReducedSyllableWord hWc).mpr ⟨s, hs, rfl⟩
        have hmem' := hc_in_all hmem
        simp only [Set.mem_iUnion, Finset.mem_coe] at hmem'
        obtain ⟨i, hi⟩ := hmem'
        exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simpa [P] using hi⟩
      rw [hWc_filt] at hsh_c
      let di : Fin ℓ → Γ.RightAngledArtinGroup := fun i ↦ evalSyllableWord Γ (Wc.filter (P i))
      have heval_c : evalSyllableWord Γ Wc = ((List.finRange ℓ).map di).prod := by
        rw [hsh_c.evalSyllableWord_eq]
        have hmap : ∀ (L : List (Fin ℓ)),
            evalSyllableWord Γ (L.map (fun i ↦ Wc.filter (P i))).flatten = (L.map di).prod := by
          intro L; induction L with
          | nil => simp
          | cons i L ih => simp [evalSyllableWord_append, ih, di]
        exact hmap (List.finRange ℓ)
      rw [heval_c]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      have hdi_supp : ∀ j, (support (di j) : Set V) ⊆ support (b j) := fun j ↦
        mem_parabolicSubgroup_iff_support_subset.mp
          (hfilt_para (support (b j) : Set V) (P j) (fun s hs ↦ by simpa [P] using hs) Wc)
      have hret_prod : retractHom Γ (support (b i) : Set V) ((List.finRange ℓ).map di).prod =
          retractHom Γ (support (b i) : Set V) (di i) := by
        rw [map_list_prod, List.map_map]
        change (List.map (fun j ↦ retractHom Γ (support (b i) : Set V) (di j))
            (List.finRange ℓ)).prod = _
        have h1 := prod_map_eq_ite (fun j ↦ retractHom Γ (support (b i) : Set V) (di j))
          i (List.finRange ℓ) (List.nodup_finRange ℓ) fun j _ hji ↦
            retractHom_eq_one_of_disjoint ((Finset.disjoint_coe.mpr (hb_disj j i hji)).mono_left
              (hdi_supp j))
        simpa using h1
      calc di i = induceHom Γ (support (b i) : Set V)
              (retractHom Γ (support (b i) : Set V) (di i)) :=
              (induceHom_retractHom_eq_self (hdi_supp i)).symm
        _ = induceHom Γ (support (b i) : Set V)
              (retractHom Γ (support (b i) : Set V) ((List.finRange ℓ).map di).prod) := by
              rw [hret_prod]
        _ = induceHom Γ (support (b i) : Set V)
              (retractHom Γ (support (b i) : Set V) (evalSyllableWord Γ Wc)) := by
              rw [heval_c]
        _ = ci i := by rw [hWc_eq]
    obtain ⟨Wg, hWg_cyc, hWg_eq⟩ := isCyclicallyReduced_iff.mp hg
    have hb_cyc : ∀ i, IsCyclicallyReduced Γ (b i) := fun i ↦ by
      let Wgi := Wg.filter (P i)
      have hmem_of_supp : ∀ {v : V}, v ∈ support g → ∃ j, v ∈ support (b j) := by
        intro v hv
        have hv' : v ∈ (support g : Set V) := hv
        rw [← hb_supp, Set.mem_iUnion] at hv'
        exact hv'
      have hsh_g := SyllableShuffleEquiv.filter_append (Γ := Γ) (P i) Wg
        fun s hs t ht hps hpt ↦ by
          obtain ⟨j, htj⟩ := hmem_of_supp (hWg_eq ▸
            (mem_support_evalSyllableWord_of_isReducedSyllableWord
              hWg_cyc.isReducedSyllableWord).mpr ⟨t, ht, rfl⟩)
          have hpt' : t.1 ∉ support (b i) := by simpa [P] using hpt
          have hji : j ≠ i := fun heq ↦ hpt' (heq ▸ htj)
          exact hb_adj i j hji.symm s.1 (by simpa [P] using hps) t.1 htj
      have hWgi_cyc : IsCyclicallyReducedSyllableWord Γ Wgi :=
        ((hsh_g.isCyclicallyReducedSyllableWord_iff).mp hWg_cyc).of_append_of_adj_left
          fun s hs t ht ↦ by
            obtain ⟨_, hps⟩ := List.mem_filter.mp hs
            obtain ⟨htW, hpt⟩ := List.mem_filter.mp ht
            obtain ⟨j, htj⟩ := hmem_of_supp (hWg_eq ▸
              (mem_support_evalSyllableWord_of_isReducedSyllableWord
                hWg_cyc.isReducedSyllableWord).mpr ⟨t, htW, rfl⟩)
            have hpt' : t.1 ∉ support (b i) := by simpa [P] using hpt
            have hji : j ≠ i := fun heq ↦ hpt' (heq ▸ htj)
            exact hb_adj i j hji.symm s.1 (by simpa [P] using hps) t.1 htj
      have hret_g : retractHom Γ (support (b i) : Set V) g =
          retractHom Γ (support (b i) : Set V) (evalSyllableWord Γ Wgi) := by
        rw [← hWg_eq, hsh_g.evalSyllableWord_eq, evalSyllableWord_append, map_mul]
        have hnot_disj : Disjoint
            (support (evalSyllableWord Γ (Wg.filter (fun s ↦ !P i s))) : Set V)
            (support (b i) : Set V) := by
          refine Set.disjoint_left.mpr fun v hv hvi ↦ ?_
          have hv' : (support (evalSyllableWord Γ (Wg.filter (fun s ↦ !P i s))) : Set V) ⊆
              {v | v ∉ support (b i)} :=
            mem_parabolicSubgroup_iff_support_subset.mp
              (hfilt_para {v | v ∉ support (b i)} (fun s ↦ !P i s)
                (fun s hs ↦ by simpa [P] using hs) Wg)
          exact hv' hv hvi
        rw [retractHom_eq_one_of_disjoint hnot_disj, mul_one]
      have hret_g' : retractHom Γ (support (b i) : Set V) g =
          retractHom Γ (support (b i) : Set V) (b i ^ t i) := by
        rw [hg_eq, map_list_prod, List.map_map]
        change (List.map (fun j ↦ retractHom Γ (support (b i) : Set V) (b j ^ t j))
            (List.finRange ℓ)).prod = _
        have h1 := prod_map_eq_ite
          (fun j ↦ retractHom Γ (support (b i) : Set V) (b j ^ t j))
          i (List.finRange ℓ) (List.nodup_finRange ℓ) fun j _ hji ↦ by
            rw [map_zpow, retractHom_eq_one_of_disjoint
              (Finset.disjoint_coe.mpr (hb_disj j i hji)), one_zpow]
        simpa using h1
      have hb_pow_supp : (support (b i ^ t i) : Set V) ⊆ support (b i) := by
        have hnat : ∀ n : ℕ, (support (b i ^ n) : Set V) ⊆ support (b i) := fun n ↦ by
          induction n with
          | zero => simp
          | succ n hn =>
            rw [pow_succ]
            exact (support_mul_subset (b i ^ n) (b i)).trans (Set.union_subset hn Set.Subset.rfl)
        obtain ⟨n, htn | htn⟩ := Int.eq_nat_or_neg (t i)
        · rw [htn, zpow_natCast]; exact hnat n
        · rw [htn, zpow_neg, zpow_natCast, Finset.coe_subset, support_inv]
          exact Finset.coe_subset.mp (hnat n)
      have hbt_eq : b i ^ t i = evalSyllableWord Γ Wgi := by
        have h1 := congrArg (induceHom Γ (support (b i) : Set V)) (hret_g'.symm.trans hret_g)
        rw [induceHom_retractHom_eq_self hb_pow_supp,
          induceHom_retractHom_eq_self (mem_parabolicSubgroup_iff_support_subset.mp
            (hfilt_para (support (b i) : Set V) (P i) (fun s hs ↦ by simpa [P] using hs) Wg))]
          at h1
        exact h1
      exact IsCyclicallyReduced.of_zpow (hbt_eq ▸ isCyclicallyReduced_iff.mpr ⟨Wgi, hWgi_cyc, rfl⟩)
        (ht i)
    have hci_mem : ∀ i, ∃ m_i : ℤ, ci i = b i ^ m_i := fun i ↦ by
      have hret_comm : Commute (retractHom Γ (support (b i) : Set V) c)
          (retractHom Γ (support (b i) : Set V) g) := hc_comm.map _
      have hret_g' : retractHom Γ (support (b i) : Set V) g =
          retractHom Γ (support (b i) : Set V) (b i ^ t i) := by
        rw [hg_eq, map_list_prod, List.map_map]
        change (List.map (fun j ↦ retractHom Γ (support (b i) : Set V) (b j ^ t j))
            (List.finRange ℓ)).prod = _
        have h1 := prod_map_eq_ite
          (fun j ↦ retractHom Γ (support (b i) : Set V) (b j ^ t j))
          i (List.finRange ℓ) (List.nodup_finRange ℓ) fun j _ hji ↦ by
            rw [map_zpow, retractHom_eq_one_of_disjoint
              (Finset.disjoint_coe.mpr (hb_disj j i hji)), one_zpow]
        simpa using h1
      rw [hret_g'] at hret_comm
      have hci_comm : Commute (ci i) (b i ^ t i) := by
        have h1 := hret_comm.map (induceHom Γ (support (b i) : Set V))
        have hsub : (support (b i ^ t i) : Set V) ⊆ support (b i) := by
          rw [Finset.coe_subset, (hb_cyc i).support_zpow (ht i)]
        have h2 : (induceHom Γ (support (b i) : Set V))
            ((retractHom Γ (support (b i) : Set V)) (b i ^ t i)) = b i ^ t i :=
          induceHom_retractHom_eq_self hsub
        change Commute (ci i) ((induceHom Γ (support (b i) : Set V))
          ((retractHom Γ (support (b i) : Set V)) (b i ^ t i))) at h1
        rwa [h2] at h1
      obtain ⟨m_i, hm_i⟩ := Subgroup.mem_zpowers_iff.mp
        (mem_zpowers_of_commute_zpow (hb_cyc i) (hb_root i) (hb_conn i) (hci_supp i)
          hci_comm (ht i))
      exact ⟨m_i, hm_i.symm⟩
    choose m hm using hci_mem
    refine ⟨(fun i ↦ Multiplicative.ofAdd (m i), z), Subtype.ext ?_⟩
    simp only [centralizerProdHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [hc_eq_prod]
    congr 2
    exact List.map_congr_left fun i _ ↦ (hm i).symm

/-- **Servatius's Centralizer Theorem (Subgroup Equality)**: for a cyclically reduced element `g`
with root-block decomposition `g = ∏ i, b i ^ t i`, the centralizer `C_{A(Γ)}(g)` equals the join
`⟨b₀, ..., b_{ℓ-1}⟩ ⊔ A_Γ(Z(g))`. -/
theorem centralizer_eq_closure_sup_parabolicSubgroup {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} (hg : IsCyclicallyReduced Γ g)
    {ℓ : ℕ} {b : Fin ℓ → Γ.RightAngledArtinGroup} {t : Fin ℓ → ℤ} (ht : ∀ i, t i ≠ 0)
    (hb_root : ∀ i, IsRootElement Γ (b i))
    (hb_conn : ∀ i, ((Γᶜ).induce (support (b i) : Set V)).Connected)
    (hb_disj : ∀ i j, i ≠ j → Disjoint (support (b i)) (support (b j)))
    (hb_supp : (⋃ i : Fin ℓ, (support (b i) : Set V)) = (support g : Set V))
    (hb_adj : ∀ i j, i ≠ j → ∀ u ∈ support (b i), ∀ v ∈ support (b j), Γ.Adj u v)
    (hb_comm : ∀ i j, Commute (b i) (b j))
    (hg_eq : g = ((List.finRange ℓ).map (fun i ↦ b i ^ t i)).prod) :
    Subgroup.centralizer {g} =
      Subgroup.closure (Set.range b) ⊔ parabolicSubgroup Γ (centralizerVerts Γ g) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro h hh
    obtain ⟨⟨m, z⟩, hmz⟩ := (centralizerProdHom_bijective hg ht hb_root hb_conn hb_disj hb_supp
      hb_adj hb_comm hg_eq).2 ⟨h, hh⟩
    have hval : ((List.finRange ℓ).map (fun i ↦ b i ^ Multiplicative.toAdd (m i))).prod *
        induceHom Γ (centralizerVerts Γ g) z = h := congrArg Subtype.val hmz
    rw [← hval]
    refine Subgroup.mul_mem _ ?_ (Subgroup.mem_sup_right (mem_parabolicSubgroup_def.mpr ⟨z, rfl⟩))
    refine Subgroup.mem_sup_left (Subgroup.list_prod_mem _ fun x hx ↦ ?_)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _
  · refine (Subgroup.closure_le (K := Subgroup.centralizer {g})).mpr ?_
    rintro _ ⟨i, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr fun g' hg' ↦ ?_
    rcases Set.mem_singleton_iff.mp hg' with rfl
    rw [hg_eq]
    refine (Commute.list_prod_right _ _ fun x hx ↦ ?_).symm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact (hb_comm i j).zpow_right _
  · intro x hx
    obtain ⟨z, rfl⟩ := mem_parabolicSubgroup_def.mp hx
    refine Subgroup.mem_centralizer_iff.mpr fun g' hg' ↦ ?_
    rcases Set.mem_singleton_iff.mp hg' with rfl
    exact (commute_of_support_adj fun u hu v hv ↦
      ((mem_parabolicSubgroup_iff_support_subset.mp (mem_parabolicSubgroup_def.mpr ⟨z, rfl⟩) hu)
        v hv).symm).symm

/-- **Servatius's Centralizer Theorem (Product Isomorphism)**: for a cyclically reduced element `g`
with root-block decomposition `g = ∏ i, b i ^ t i`, `C_{A(Γ)}(g)` is canonically isomorphic to
`(Fin ℓ → Multiplicative ℤ) × A(Γ[Z(g)])`. -/
def centralizerEquivProd {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsCyclicallyReduced Γ g) {ℓ : ℕ} {b : Fin ℓ → Γ.RightAngledArtinGroup} {t : Fin ℓ → ℤ}
    (ht : ∀ i, t i ≠ 0) (hb_root : ∀ i, IsRootElement Γ (b i))
    (hb_conn : ∀ i, ((Γᶜ).induce (support (b i) : Set V)).Connected)
    (hb_disj : ∀ i j, i ≠ j → Disjoint (support (b i)) (support (b j)))
    (hb_supp : (⋃ i : Fin ℓ, (support (b i) : Set V)) = (support g : Set V))
    (hb_adj : ∀ i j, i ≠ j → ∀ u ∈ support (b i), ∀ v ∈ support (b j), Γ.Adj u v)
    (hb_comm : ∀ i j, Commute (b i) (b j))
    (hg_eq : g = ((List.finRange ℓ).map (fun i ↦ b i ^ t i)).prod) :
    Subgroup.centralizer {g} ≃*
      (Fin ℓ → Multiplicative ℤ) × (Γ.induce (centralizerVerts Γ g)).RightAngledArtinGroup :=
  (MulEquiv.ofBijective (centralizerProdHom hb_supp hb_comm hg_eq)
    (centralizerProdHom_bijective hg ht hb_root hb_conn hb_disj hb_supp hb_adj hb_comm hg_eq)).symm

/-- Evaluating the inverse of `centralizerEquivProd` at `(m, z)`. -/
@[simp, grind =] theorem centralizerEquivProd_symm_apply {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} (hg : IsCyclicallyReduced Γ g) {ℓ : ℕ}
    {b : Fin ℓ → Γ.RightAngledArtinGroup} {t : Fin ℓ → ℤ} (ht : ∀ i, t i ≠ 0)
    (hb_root : ∀ i, IsRootElement Γ (b i))
    (hb_conn : ∀ i, ((Γᶜ).induce (support (b i) : Set V)).Connected)
    (hb_disj : ∀ i j, i ≠ j → Disjoint (support (b i)) (support (b j)))
    (hb_supp : (⋃ i : Fin ℓ, (support (b i) : Set V)) = (support g : Set V))
    (hb_adj : ∀ i j, i ≠ j → ∀ u ∈ support (b i), ∀ v ∈ support (b j), Γ.Adj u v)
    (hb_comm : ∀ i j, Commute (b i) (b j))
    (hg_eq : g = ((List.finRange ℓ).map (fun i ↦ b i ^ t i)).prod)
    (m : Fin ℓ → Multiplicative ℤ)
    (z : (Γ.induce (centralizerVerts Γ g)).RightAngledArtinGroup) :
    ((centralizerEquivProd hg ht hb_root hb_conn hb_disj hb_supp hb_adj hb_comm hg_eq).symm
      (m, z)).val =
      ((List.finRange ℓ).map (fun i ↦ b i ^ Multiplicative.toAdd (m i))).prod *
        induceHom Γ (centralizerVerts Γ g) z := by
  simp [centralizerEquivProd, centralizerProdHom]

/-- **Servatius's Centralizer Theorem (Arbitrary Elements)**: every `g ∈ A(Γ)` conjugates to a
cyclically reduced element `g₀ = h⁻¹ * g * h` whose centralizer decomposes as
`(Fin ℓ → Multiplicative ℤ) × A(Γ[Z(g₀)])`. -/
theorem exists_centralizer_equiv_prod (Γ : SimpleGraph V) (g : Γ.RightAngledArtinGroup) :
    ∃ (h : Γ.RightAngledArtinGroup) (ℓ : ℕ),
      IsCyclicallyReduced Γ (h⁻¹ * g * h) ∧
      Nonempty (Subgroup.centralizer {g} ≃*
        (Fin ℓ → Multiplicative ℤ) ×
          (Γ.induce (centralizerVerts Γ (h⁻¹ * g * h))).RightAngledArtinGroup) := by
  obtain ⟨h, hg₀⟩ := exists_conj_isCyclicallyReduced Γ g
  obtain ⟨ℓ, b, t, ht, _, hb_root, hb_conn, hb_disj, hb_supp, hb_adj, hb_comm, hg₀_eq⟩ :=
    blockDecomposition_of_isCyclicallyReduced hg₀
  have ht' : ∀ i, (t i : ℤ) ≠ 0 := fun i ↦ Int.natCast_ne_zero.mpr (by have := ht i; omega)
  have hg₀_eq' : h⁻¹ * g * h = ((List.finRange ℓ).map (fun i ↦ b i ^ (t i : ℤ))).prod := by
    simpa [zpow_natCast] using hg₀_eq
  have himg : (MulAut.conj h⁻¹) '' ({g} : Set Γ.RightAngledArtinGroup) = {h⁻¹ * g * h} := by
    simp
  exact ⟨h, ℓ, hg₀, ⟨((MulAut.conj h⁻¹).centralizerMap himg).trans
    (centralizerEquivProd hg₀ ht' hb_root hb_conn hb_disj hb_supp hb_adj hb_comm hg₀_eq')⟩⟩

/-- **Single-Block Centralizer (Subgroup Equality)**: if `g` is cyclically reduced, a root
element, and `Γᶜ[supp(g)]` is connected, then `C_{A(Γ)}(g) = ⟨g⟩ ⊔ A_Γ(Z(g))`. -/
theorem centralizer_eq_zpowers_sup_parabolicSubgroup {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} (hg_cyc : IsCyclicallyReduced Γ g)
    (hg_root : IsRootElement Γ g) (hg_conn : ((Γᶜ).induce (support g : Set V)).Connected) :
    Subgroup.centralizer {g} =
      Subgroup.zpowers g ⊔ parabolicSubgroup Γ (centralizerVerts Γ g) := by
  have h1 := centralizer_eq_closure_sup_parabolicSubgroup (ℓ := 1) (b := fun _ ↦ g)
    (t := fun _ ↦ 1) hg_cyc (fun _ ↦ one_ne_zero) (fun _ ↦ hg_root) (fun _ ↦ hg_conn)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (by ext; simp) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (fun _ _ ↦ Commute.refl g) (by simp)
  simpa [Set.range_const, Subgroup.zpowers_eq_closure] using h1

/-- **Single-Block Centralizer (Product Isomorphism)**: under the single-block hypotheses,
`C_{A(Γ)}(g) ≃* Multiplicative ℤ × A(Γ[Z(g)])`. -/
def centralizerSingleBlockEquivProd {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg_cyc : IsCyclicallyReduced Γ g) (hg_root : IsRootElement Γ g)
    (hg_conn : ((Γᶜ).induce (support g : Set V)).Connected) :
    Subgroup.centralizer {g} ≃*
      Multiplicative ℤ × (Γ.induce (centralizerVerts Γ g)).RightAngledArtinGroup :=
  (centralizerEquivProd (ℓ := 1) (b := fun _ ↦ g) (t := fun _ ↦ 1) hg_cyc
    (fun _ ↦ one_ne_zero) (fun _ ↦ hg_root) (fun _ ↦ hg_conn)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (by ext; simp) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (fun _ _ ↦ Commute.refl g) (by simp)).trans
    (MulEquiv.prodCongr (MulEquiv.funUnique (Fin 1) (Multiplicative ℤ)) (MulEquiv.refl _))

private lemma finset_noncommProd_eq_toList_prod {α β : Type*} [Monoid β]
    (s : Finset α) (f : α → β) (comm : (s : Set α).Pairwise (Function.onFun Commute f)) :
    s.noncommProd f comm = (s.toList.map f).prod := by
  have haux : ∀ (m : Multiset α) (hm : m = (s.toList : Multiset α))
      (hc : {x | x ∈ m.map f}.Pairwise Commute),
      (m.map f).noncommProd hc = (s.toList.map f).prod := by
    intro m hm hc
    subst hm
    exact Multiset.noncommProd_coe _ _
  exact haux s.val s.coe_toList.symm _

/-- **Disjoint-Clique Single-Block Corollary**: if `S₀, T₀ ⊆ V` are finite nonempty disjoint cliques
in `Γ` with no `Γ`-edge between `S₀` and `T₀`, then the product `g` of generators in `S₀` followed
by `T₀` is cyclically reduced, a root element, has connected complement support `S₀ ∪ T₀`, and
satisfies `C_{A(Γ)}(g) = ⟨g⟩ ⊔ A_Γ(Z(g)) ≃* Multiplicative ℤ × A(Γ[Z(g)])`. -/
theorem centralizer_clique_mul_clique {Γ : SimpleGraph V} {S₀ T₀ : Finset V}
    (hS₀_ne : S₀.Nonempty) (hT₀_ne : T₀.Nonempty) (hdisj : Disjoint S₀ T₀)
    (hS₀ : Γ.IsClique (S₀ : Set V)) (hT₀ : Γ.IsClique (T₀ : Set V))
    (hno : ∀ u ∈ S₀, ∀ v ∈ T₀, ¬ Γ.Adj u v) :
    let g : Γ.RightAngledArtinGroup :=
      S₀.noncommProd Γ.raagGen (fun _ hu _ hv hne ↦ Γ.commute_raagGen_of_adj (hS₀ hu hv hne)) *
      T₀.noncommProd Γ.raagGen (fun _ hu _ hv hne ↦ Γ.commute_raagGen_of_adj (hT₀ hu hv hne))
    IsCyclicallyReduced Γ g ∧
    IsRootElement Γ g ∧
    (support g : Set V) = (S₀ : Set V) ∪ (T₀ : Set V) ∧
    ((Γᶜ).induce (support g : Set V)).Connected ∧
    Subgroup.centralizer {g} = Subgroup.zpowers g ⊔ parabolicSubgroup Γ (centralizerVerts Γ g) ∧
    Nonempty (Subgroup.centralizer {g} ≃*
      Multiplicative ℤ × (Γ.induce (centralizerVerts Γ g)).RightAngledArtinGroup) := by
  intro g
  let toSyl : V → Syllable V := fun v ↦ (v, ⟨1, Int.one_ne_zero⟩)
  let W_S : List (Syllable V) := S₀.toList.map toSyl
  let W_T : List (Syllable V) := T₀.toList.map toSyl
  let W := W_S ++ W_T
  have heval_list : ∀ (L : List V), evalSyllableWord Γ (L.map toSyl) = (L.map Γ.raagGen).prod := by
    intro L; induction L with
    | nil => simp
    | cons v L ih => simp [evalSyllableWord_cons, toSyl, ih]
  have hS_prod : S₀.noncommProd Γ.raagGen (fun _ hu _ hv hne ↦
      Γ.commute_raagGen_of_adj (hS₀ hu hv hne)) = (S₀.toList.map Γ.raagGen).prod :=
    finset_noncommProd_eq_toList_prod S₀ Γ.raagGen _
  have hT_prod : T₀.noncommProd Γ.raagGen (fun _ hu _ hv hne ↦
      Γ.commute_raagGen_of_adj (hT₀ hu hv hne)) = (T₀.toList.map Γ.raagGen).prod :=
    finset_noncommProd_eq_toList_prod T₀ Γ.raagGen _
  have hg_eval : evalSyllableWord Γ W = g := by
    rw [evalSyllableWord_append, heval_list, heval_list, ← hS_prod, ← hT_prod]
  have hW_nodup : (W.map Prod.fst).Nodup := by
    have hmap_S : W_S.map Prod.fst = S₀.toList := by simp [W_S, toSyl, Function.comp_def]
    have hmap_T : W_T.map Prod.fst = T₀.toList := by simp [W_T, toSyl, Function.comp_def]
    rw [List.map_append, hmap_S, hmap_T, List.nodup_append]
    refine ⟨S₀.nodup_toList, T₀.nodup_toList, fun u hu v hv heq ↦ ?_⟩
    subst heq
    exact Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hv)
  have hW_red : IsReducedSyllableWord Γ W := by
    rw [isReducedSyllableWord_iff]
    intro i j hij hv
    have hlen_map : (W.map Prod.fst).length = W.length := List.length_map _
    have hinj := hW_nodup.getElem_inj_iff (i := i.val) (j := j.val)
      (hi := by rw [hlen_map]; exact i.isLt) (hj := by rw [hlen_map]; exact j.isLt)
    have hget_eq : (W.map Prod.fst)[i.val]'(by rw [hlen_map]; exact i.isLt) =
        (W.map Prod.fst)[j.val]'(by rw [hlen_map]; exact j.isLt) := by
      simpa [List.getElem_map] using hv
    have hij_eq : i.val = j.val := hinj.mp hget_eq
    change i.val < j.val at hij
    omega
  have hW_cyc : IsCyclicallyReducedSyllableWord Γ W := by
    rw [isCyclicallyReducedSyllableWord_iff]
    refine ⟨hW_red, fun W' hsh a b N hW' hab ↦ ?_⟩
    have hnd' : (W'.map Prod.fst).Nodup := (hsh.perm.map Prod.fst).nodup_iff.mp hW_nodup
    subst hW'
    have hnd'' : (a.1 :: (N.map Prod.fst ++ [b.1])).Nodup := by
      simpa [List.cons_append] using hnd'
    exact (List.nodup_cons.mp hnd'').1 (by simp [hab])
  have hg_cyc : IsCyclicallyReduced Γ g := isCyclicallyReduced_iff.mpr ⟨W, hW_cyc, hg_eval⟩
  have hg_supp : (support g : Set V) = (S₀ : Set V) ∪ (T₀ : Set V) := by
    ext v
    simp only [Finset.mem_coe, Set.mem_union]
    rw [← hg_eval, mem_support_evalSyllableWord_of_isReducedSyllableWord hW_red]
    simp only [W, W_S, W_T, List.mem_append, List.mem_map, toSyl, Finset.mem_toList]
    constructor
    · rintro ⟨s, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, rfl⟩
      · exact Or.inl hu
      · exact Or.inr hu
    · rintro (hv | hv)
      · exact ⟨toSyl v, Or.inl ⟨v, hv, rfl⟩, rfl⟩
      · exact ⟨toSyl v, Or.inr ⟨v, hv, rfl⟩, rfl⟩
  have hg_root : IsRootElement Γ g := by
    classical
    obtain ⟨v₀, hv₀⟩ := hS₀_ne
    refine isRootElement_of_toFinsuppInt_eq_one_or_neg_one (v := v₀) (Or.inl ?_)
    have htoAdd_list : ∀ (L : List V), L.Nodup →
        Multiplicative.toAdd (Γ.toFinsuppInt (L.map Γ.raagGen).prod) v₀ =
          if v₀ ∈ L then (1 : ℤ) else 0 := by
      intro L hnd
      induction L with
      | nil => simp
      | cons x L ih =>
        obtain ⟨hxL, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.prod_cons, map_mul, toAdd_mul,
          SimpleGraph.toFinsuppInt_raagGen, toAdd_ofAdd, FunLike.coe_add, Pi.add_apply,
          Finsupp.single_apply, ih hnd', List.mem_cons]
        by_cases hxv : x = v₀
        · subst hxv
          simp [hxL]
        · have hvx : v₀ ≠ x := fun h ↦ hxv h.symm
          by_cases hvL : v₀ ∈ L <;> simp [hvx, hvL]
    dsimp only [g]
    rw [hS_prod, hT_prod, map_mul, toAdd_mul, FunLike.coe_add, Pi.add_apply,
      htoAdd_list S₀.toList S₀.nodup_toList, htoAdd_list T₀.toList T₀.nodup_toList]
    have hv₀S : v₀ ∈ S₀.toList := Finset.mem_toList.mpr hv₀
    have hv₀T : v₀ ∉ T₀.toList := fun hmem ↦
      Finset.disjoint_left.mp hdisj hv₀ (Finset.mem_toList.mp hmem)
    simp [hv₀S, hv₀T]
  have hg_conn : ((Γᶜ).induce (support g : Set V)).Connected := by
    obtain ⟨u₀, hu₀⟩ := hS₀_ne
    obtain ⟨v₀, hv₀⟩ := hT₀_ne
    have hu₀g : u₀ ∈ support g := by
      change u₀ ∈ (support g : Set V); rw [hg_supp]; exact Or.inl hu₀
    have hv₀g : v₀ ∈ support g := by
      change v₀ ∈ (support g : Set V); rw [hg_supp]; exact Or.inr hv₀
    have hadj_comp : ∀ u (hu : u ∈ S₀) v (hv : v ∈ T₀),
        ((Γᶜ).induce (support g : Set V)).Adj
          ⟨u, hg_supp ▸ Or.inl hu⟩ ⟨v, hg_supp ▸ Or.inr hv⟩ := fun u hu v hv ↦
      ⟨fun (h : ((Function.Embedding.subtype _ : (support g : Set V) ↪ V) ⟨u, _⟩) =
          (Function.Embedding.subtype _ : (support g : Set V) ↪ V) ⟨v, _⟩) ↦
        Finset.disjoint_left.mp hdisj hu (by change u = v at h; exact h ▸ hv), hno u hu v hv⟩
    have : Nonempty (support g : Set V) := ⟨⟨u₀, hu₀g⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have hreach_u₀ : ∀ z (hz : z ∈ support g),
        ((Γᶜ).induce (support g : Set V)).Reachable ⟨z, hz⟩ ⟨u₀, hu₀g⟩ := by
      intro z hz
      have hz' : z ∈ (S₀ : Set V) ∪ (T₀ : Set V) := hg_supp ▸ (hz : z ∈ (support g : Set V))
      rcases hz' with hzS | hzT
      · exact (hadj_comp z hzS v₀ hv₀).reachable.trans
          (hadj_comp u₀ hu₀ v₀ hv₀).reachable.symm
      · exact (hadj_comp u₀ hu₀ z hzT).reachable.symm
    exact (hreach_u₀ x hx).trans (hreach_u₀ y hy).symm
  exact ⟨hg_cyc, hg_root, hg_supp, hg_conn,
    centralizer_eq_zpowers_sup_parabolicSubgroup hg_cyc hg_root hg_conn,
    ⟨centralizerSingleBlockEquivProd hg_cyc hg_root hg_conn⟩⟩

/-- **Necessity of Root Generators**: on `(⊥ : SimpleGraph (Fin 2))`, `raagGen 0` commutes with
`(raagGen 0) ^ 2` (and `Z((raagGen 0) ^ 2) = ∅`), yet `raagGen 0` is not in
`⟨(raagGen 0) ^ 2⟩ ⊔ A_⊥(Z((raagGen 0) ^ 2))`. -/
theorem raagGen_mem_centralizer_zpow_notMem_zpowers_sup_parabolicSubgroup :
    let Γ : SimpleGraph (Fin 2) := ⊥
    Γ.raagGen 0 ∈ Subgroup.centralizer {Γ.raagGen 0 ^ (2 : ℤ)} ∧
    Γ.raagGen 0 ∉ Subgroup.zpowers (Γ.raagGen 0 ^ (2 : ℤ)) ⊔
      parabolicSubgroup Γ (centralizerVerts Γ (Γ.raagGen 0 ^ (2 : ℤ))) := by
  intro Γ
  refine ⟨Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_, fun hmem ↦ ?_⟩
  · rcases Set.mem_singleton_iff.mp hy with rfl
    exact (Commute.refl _).zpow_left 2
  · have hZ : centralizerVerts Γ (Γ.raagGen 0 ^ (2 : ℤ)) = ∅ := by
      ext v
      simp only [centralizerVerts, Set.mem_ofPred_eq,
        support_raagGen_zpow (by decide : (2 : ℤ) ≠ 0), Finset.mem_singleton, forall_eq,
        Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ h
    rw [hZ, parabolicSubgroup_empty, sup_bot_eq] at hmem
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hcoord := congrArg (fun x ↦ Multiplicative.toAdd (Γ.toFinsuppInt x) 0) hk
    simp only [map_zpow, toAdd_zpow, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply,
      SimpleGraph.toFinsuppInt_raagGen, toAdd_ofAdd, Finsupp.single_eq_same] at hcoord
    omega

/-- **Positive Witness on `pathGraph 4`**: `g = raagGen 0 * raagGen 3` is a single-block element
with `Z(g) = ∅`, `C(g) = ⟨g⟩`, and `C(g) ≃* Multiplicative ℤ`. -/
theorem centralizer_pathGraphFour_witness :
    let Γ := SimpleGraph.pathGraph 4
    let g := Γ.raagGen 0 * Γ.raagGen 3
    centralizerVerts Γ g = ∅ ∧
    Subgroup.centralizer {g} = Subgroup.zpowers g ∧
    Nonempty (Subgroup.centralizer {g} ≃* Multiplicative ℤ) := by
  intro Γ g
  have hres := centralizer_clique_mul_clique (Γ := Γ) (S₀ := {0}) (T₀ := {3})
    (Finset.singleton_nonempty 0) (Finset.singleton_nonempty 3)
    (by decide) (by simp) (by simp) (by decide)
  have hg_eq : g = ({0} : Finset (Fin 4)).noncommProd Γ.raagGen (fun _ hu _ hv hne ↦
        Γ.commute_raagGen_of_adj
          ((by simp : Γ.IsClique (({0} : Finset (Fin 4)) : Set (Fin 4))) hu hv hne)) *
      ({3} : Finset (Fin 4)).noncommProd Γ.raagGen (fun _ hu _ hv hne ↦
        Γ.commute_raagGen_of_adj
          ((by simp : Γ.IsClique (({3} : Finset (Fin 4)) : Set (Fin 4))) hu hv hne)) := by
    simp [g]
  rcases hres with ⟨_, _, hsupp, _, hcent, ⟨heq⟩⟩
  rw [← hg_eq] at hsupp hcent heq
  have hZ : centralizerVerts Γ g = ∅ := by
    ext v
    simp only [centralizerVerts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    fin_cases v
    · refine ⟨0, ?_, by decide⟩
      change (0 : Fin 4) ∈ (support g : Set (Fin 4)); rw [hsupp]; simp
    · refine ⟨3, ?_, by decide⟩
      change (3 : Fin 4) ∈ (support g : Set (Fin 4)); rw [hsupp]; simp
    · refine ⟨0, ?_, by decide⟩
      change (0 : Fin 4) ∈ (support g : Set (Fin 4)); rw [hsupp]; simp
    · refine ⟨0, ?_, by decide⟩
      change (0 : Fin 4) ∈ (support g : Set (Fin 4)); rw [hsupp]; simp
  refine ⟨hZ, ?_, ⟨?_⟩⟩
  · simpa [hZ] using hcent
  · rw [hZ] at heq
    have htriv : ∀ x : (Γ.induce (∅ : Set (Fin 4))).RightAngledArtinGroup, 1 = x :=
      raag_hom_ext (f₁ := 1) (f₂ := MonoidHom.id _) fun ⟨_, h⟩ ↦ h.elim
    let e_empty : (Γ.induce (∅ : Set (Fin 4))).RightAngledArtinGroup ≃* Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ 1
        left_inv := fun x ↦ htriv x
        right_inv := fun () ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact heq.trans ((MulEquiv.prodCongr (MulEquiv.refl _) e_empty).trans
      (MulEquiv.prodUnique (M := Multiplicative ℤ) (N := Unit)))

/-- **Positive Witness on `starGraph (2 : Fin 3)`**: `g = raagGen 0 * raagGen 1` has
`Z(g) = {2}`, `C(g) = ⟨g⟩ ⊔ A_Γ({2})`, and `C(g) ≃* Multiplicative ℤ × Multiplicative ℤ`. -/
theorem centralizer_starGraph_fin3_witness :
    let Γ := SimpleGraph.starGraph (2 : Fin 3)
    let g := Γ.raagGen 0 * Γ.raagGen 1
    centralizerVerts Γ g = {2} ∧
    Subgroup.centralizer {g} = Subgroup.zpowers g ⊔ parabolicSubgroup Γ {2} ∧
    Nonempty (Subgroup.centralizer {g} ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  intro Γ g
  have hres := centralizer_clique_mul_clique (Γ := Γ) (S₀ := {0}) (T₀ := {1})
    (Finset.singleton_nonempty 0) (Finset.singleton_nonempty 1)
    (by decide) (by simp) (by simp) (by decide)
  have hg_eq : g = ({0} : Finset (Fin 3)).noncommProd Γ.raagGen (fun _ hu _ hv hne ↦
        Γ.commute_raagGen_of_adj
          ((by simp : Γ.IsClique (({0} : Finset (Fin 3)) : Set (Fin 3))) hu hv hne)) *
      ({1} : Finset (Fin 3)).noncommProd Γ.raagGen (fun _ hu _ hv hne ↦
        Γ.commute_raagGen_of_adj
          ((by simp : Γ.IsClique (({1} : Finset (Fin 3)) : Set (Fin 3))) hu hv hne)) := by
    simp [g]
  rcases hres with ⟨_, _, hsupp, _, hcent, ⟨heq⟩⟩
  rw [← hg_eq] at hsupp hcent heq
  have hZ : centralizerVerts Γ g = {2} := by
    ext v
    simp only [centralizerVerts, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hsupp' : ∀ u : Fin 3, u ∈ support g ↔ u = 0 ∨ u = 1 := fun u ↦ by
      change u ∈ (support g : Set (Fin 3)) ↔ _
      rw [hsupp]
      simp [or_comm]
    simp only [hsupp']
    fin_cases v
    · constructor
      · intro h; exact absurd (h 0 (Or.inl rfl)) (by decide)
      · intro h; exact absurd h (by decide)
    · constructor
      · intro h; exact absurd (h 0 (Or.inl rfl)) (by decide)
      · intro h; exact absurd h (by decide)
    · constructor
      · intro _; rfl
      · intro _ u hu; rcases hu with rfl | rfl <;> decide
  refine ⟨hZ, ?_, ⟨?_⟩⟩
  · simpa [hZ] using hcent
  · rw [hZ] at heq
    let toF : (Γ.induce ({2} : Set (Fin 3))).RightAngledArtinGroup →* Multiplicative ℤ :=
      { toFun := fun x ↦ Multiplicative.ofAdd
          (Multiplicative.toAdd ((Γ.induce ({2} : Set (Fin 3))).toFinsuppInt x) ⟨2, rfl⟩)
        map_one' := by simp
        map_mul' := fun x y ↦ by simp }
    let invF : Multiplicative ℤ →* (Γ.induce ({2} : Set (Fin 3))).RightAngledArtinGroup :=
      { toFun := fun k ↦ (Γ.induce ({2} : Set (Fin 3))).raagGen ⟨2, rfl⟩ ^ Multiplicative.toAdd k
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [zpow_add] }
    have hleft : ∀ x, (invF.comp toF) x = (MonoidHom.id _) x :=
      raag_hom_ext fun ⟨u, hu⟩ ↦ by
        rcases Set.mem_singleton_iff.mp hu with rfl
        simp [invF, toF, SimpleGraph.toFinsuppInt_raagGen]
    let e_ind : (Γ.induce ({2} : Set (Fin 3))).RightAngledArtinGroup ≃* Multiplicative ℤ :=
      { toFun := toF
        invFun := invF
        left_inv := hleft
        right_inv := fun k ↦ by simp [invF, toF, SimpleGraph.toFinsuppInt_raagGen]
        map_mul' := toF.map_mul }
    exact heq.trans (MulEquiv.prodCongr (MulEquiv.refl _) e_ind)

end ServatiusCentralizer

end RightAngledArtinGroup

end SimpleGraph

end
