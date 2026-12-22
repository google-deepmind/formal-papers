module

public import PaperLib.InformationTheory.NetworkInformation.CodedCaching.Basic
public import PaperLib.InformationTheory.NetworkInformation.CodedCaching.ContinuousRate

/-!
# Maddah-Ali--Niesen Coded Caching Scheme and Redundant-Demand Cancellation

This module constructs the centralized Maddah-Ali--Niesen (MN) uncoded-prefetching and XOR coded
delivery scheme over $\mathbb{F}_2^B$ on arbitrary finite user and file index types `User` and
`File` (`mnScheme`), together with the Yu--Maddah-Ali--Avestimehr leader-set redundant-demand
cancellation rule, zero-error decoding over all demand vectors, exact rate formulas matching
`PaperLib.InformationTheory.continuousMNRate`, and non-degenerate concrete instantiations.

For parameters `t ≤ K := Fintype.card User` and `1 ≤ B`, each file in `mnFileWord User t B` is
split into $\binom{K}{t}$ subfiles indexed by $t$-element user subsets, each user `u` stores all
subfiles indexed by subsets containing `u` (`mnPlace`), and for each demand `d : User → File`
a fixed leader subset `mnLeaderSet d` containing one representative user per requested file is
selected so that delivery (`mnDeliver`) broadcasts only the XOR packets `mnXorPacket` whose
$(t + 1)$-subsets meet `mnLeaderSet d`.

## Main definitions

- `PaperLib.InformationTheory.mnFileWord`, `PaperLib.InformationTheory.mnCacheType`,
  `PaperLib.InformationTheory.mnPlace`: subfile-indexed file alphabet and uncoded cache placement.
- `PaperLib.InformationTheory.mnLeader`, `PaperLib.InformationTheory.mnLeaderSet`,
  `PaperLib.InformationTheory.mnXorPacket`, `PaperLib.InformationTheory.mnBlock`,
  `PaperLib.InformationTheory.mnCancelFamily`, `PaperLib.InformationTheory.mnMsgType`,
  `PaperLib.InformationTheory.mnDeliver`, `PaperLib.InformationTheory.mnReconstructPacket`,
  `PaperLib.InformationTheory.mnDecode`: leader-set selection, XOR packets, cancellation family,
  and broadcast/decoding maps.
- `PaperLib.InformationTheory.mnScheme`: centralized Maddah-Ali--Niesen `CachingScheme` instance.

## Main results

- `PaperLib.InformationTheory.mnFileWord_card`,
  `PaperLib.InformationTheory.two_le_card_mnFileWord`,
  `PaperLib.InformationTheory.mnCacheType_log_card`.
- `PaperLib.InformationTheory.mnLeaderSet_card`,
  `PaperLib.InformationTheory.mnLeaderSet_injOn`,
  `PaperLib.InformationTheory.exists_mem_mnLeaderSet_eq`.
- `PaperLib.InformationTheory.mnXorPacket_eq_sum_leader_intersect`,
  `PaperLib.InformationTheory.mnDecode_correct`.
- `PaperLib.InformationTheory.mnScheme_rate`,
  `PaperLib.InformationTheory.mnScheme_rate_eq_continuousMNRate`,
  `PaperLib.InformationTheory.mnScheme_peakRate`,
  `PaperLib.InformationTheory.mnScheme_peakRate_eq_continuousMNRate`,
  `PaperLib.InformationTheory.mnScheme_peakRate_of_le`,
  `PaperLib.InformationTheory.mnScheme_peakRate_eq_div`.
- Concrete non-degenerate witnesses: `PaperLib.InformationTheory.mnScheme_four_four_two_peakRate`,
  `PaperLib.InformationTheory.mnScheme_three_three_one_const_lt_peakRate`,
  `PaperLib.InformationTheory.mnScheme_two_two_one_tight`.

## References

- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press, 2011
  (DOI: 10.1017/CBO9781139030687, ISBN: 978-1-107-00873-1).
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006 (DOI: 10.1002/047174882x, ISBN: 978-0-471-24195-9).
- M. A. Maddah-Ali and U. Niesen, "Fundamental Limits of Caching," *IEEE Transactions on
  Information Theory*, 2014 (DOI: 10.1109/TIT.2014.2306938).
- Q. Yu, M. A. Maddah-Ali, and A. S. Avestimehr, "The Exact Rate-Memory Tradeoff for Caching With
  Uncoded Prefetching," *IEEE Transactions on Information Theory*, 2018
  (DOI: 10.1109/tit.2017.2785237).
* Ciyuan Zhang, Su Wang, Vaneet Aggarwal, Borja Peleato, *Coded Caching with Heterogeneous User
  Profiles*, arXiv:2201.10646 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Bit-vector characteristic-two and subtype helpers -/

private lemma zmod2_word_add_self {B : ℕ} (x : Fin B → ZMod 2) : x + x = 0 :=
  funext fun b ↦ CharTwo.add_self_eq_zero (x b)

private lemma zmod2_word_add_cancel_right {B : ℕ} (a b : Fin B → ZMod 2) : a + b + b = a := by
  rw [add_assoc, zmod2_word_add_self, add_zero]

private lemma zmod2_word_eq_of_add_eq_zero {B : ℕ} {a b : Fin B → ZMod 2} (h : a + b = 0) :
    a = b := by
  calc a = a + (b + b) := by rw [zmod2_word_add_self, add_zero]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = b := by rw [h, zero_add]

private lemma subtype_heq {α : Type*} {p q : α → Prop} (hpq : p = q)
    {a : Subtype p} {b : Subtype q} (hab : a.val = b.val) : HEq a b := by
  subst hpq; exact heq_of_eq (Subtype.ext hab)

private lemma finset_inter_insert_of_mem {α : Type*} [DecidableEq α] {x : α}
    {T A : Finset α} (hx : x ∈ A) : insert x T ∩ A = insert x (T ∩ A) := by
  ext z; simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨h, hzA⟩ ↦ h.elim Or.inl (fun hzT ↦ Or.inr ⟨hzT, hzA⟩),
    fun h ↦ h.elim (fun hzx ↦ ⟨Or.inl hzx, hzx ▸ hx⟩) (fun ⟨hzT, hzA⟩ ↦ ⟨Or.inr hzT, hzA⟩)⟩

private lemma finset_inter_insert_of_notMem {α : Type*} [DecidableEq α] {x : α}
    {T A : Finset α} (hx : x ∉ A) : insert x T ∩ A = T ∩ A := by
  ext z; simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨h, hzA⟩ ↦ ⟨h.resolve_left (fun hzx ↦ hx (hzx ▸ hzA)), hzA⟩,
    fun ⟨hzT, hzA⟩ ↦ ⟨Or.inr hzT, hzA⟩⟩

/-! ### File alphabet, uncoded placement, and memory feasibility -/

section Placement

/-- File alphabet $\mathcal{W} = (\mathbb{F}_2^B)^{\mathcal{S}_t}$ of `B`-bit subfile vectors
indexed by the `t`-element subsets of `User`. -/
abbrev mnFileWord (User : Type*) [Fintype User] (t B : ℕ) : Type _ :=
  ↥((Finset.univ : Finset User).powersetCard t) → (Fin B → ZMod 2)

/-- Exact cardinality of the Maddah-Ali--Niesen file alphabet:
`2 ^ (B * (Fintype.card User).choose t)`. -/
theorem mnFileWord_card (User : Type*) [Fintype User] [DecidableEq User] (t B : ℕ) :
    Fintype.card (mnFileWord User t B) = 2 ^ (B * (Fintype.card User).choose t) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card 2, Fintype.card_fin, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, ← pow_mul, mul_comm]

/-- For `t ≤ Fintype.card User` and `1 ≤ B`, the file alphabet has cardinality at least `2`. -/
theorem two_le_card_mnFileWord {User : Type*} [Fintype User] [DecidableEq User] {t B : ℕ}
    (ht : t ≤ Fintype.card User) (hB : 1 ≤ B) :
    2 ≤ Fintype.card (mnFileWord User t B) := by
  rw [mnFileWord_card]
  exact le_self_pow₀ (by norm_num) (Nat.mul_pos hB (Nat.choose_pos ht)).ne'

/-- Local cache alphabet $\mathcal{Z}_u$ for user `u`, storing all subfiles `(f, T)` with
`u ∈ T` and `|T| = t`. -/
abbrev mnCacheType (User File : Type*) [Fintype User] [DecidableEq User]
    (t B : ℕ) (u : User) : Type _ :=
  File → ↥(((Finset.univ : Finset User).powersetCard t).filter (u ∈ ·)) → (Fin B → ZMod 2)

section
variable {User File : Type*} [Fintype User] [DecidableEq User]

/-- Uncoded placement map $\phi_u(w) = (w_{f, T})_{f \in \mathcal{F},\, u \in T}$ storing all
subfiles whose `t`-subset index contains user `u`. -/
@[expose] def mnPlace (t B : ℕ) (u : User) (w : File → mnFileWord User t B) :
    mnCacheType User File t B u :=
  fun f T ↦ w f ⟨T.val, (Finset.mem_filter.mp T.property).1⟩

/-- Definitional unfolding of `PaperLib.InformationTheory.mnPlace`. -/
lemma mnPlace_def (t B : ℕ) (u : User) (w : File → mnFileWord User t B) :
    mnPlace t B u w = fun f T ↦ w f ⟨T.val, (Finset.mem_filter.mp T.property).1⟩ := rfl

/-- Evaluation of `PaperLib.InformationTheory.mnPlace` at file `f` and cached subfile index `T`.
-/
@[simp, grind =]
lemma mnPlace_apply (t B : ℕ) (u : User) (w : File → mnFileWord User t B) (f : File)
    (T : ↥(((Finset.univ : Finset User).powersetCard t).filter (u ∈ ·))) :
    mnPlace t B u w f T = w f ⟨T.val, (Finset.mem_filter.mp T.property).1⟩ := rfl

end

/-- When `t = 0`, every user's cache alphabet is trivial (`card = 1`). -/
theorem mnCacheType_card_zero (User File : Type*) [Fintype User] [DecidableEq User]
    [Fintype File] [DecidableEq File] (B : ℕ) (u : User) :
    Fintype.card (mnCacheType User File 0 B u) = 1 := by
  have hflt : ((Finset.univ : Finset User).powersetCard 0).filter (u ∈ ·) = ∅ := by
    rw [Finset.powersetCard_zero, Finset.filter_singleton]; simp
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, hflt, Finset.card_empty, pow_zero,
    one_pow]

/-- For `1 ≤ t`, user `u`'s cache stores `(Fintype.card User - 1).choose (t - 1)` subfiles per
file, giving total cache alphabet cardinality `2 ^ (B * N * (K - 1).choose (t - 1))`. -/
theorem mnCacheType_card_of_pos (User File : Type*) [Fintype User] [DecidableEq User]
    [Fintype File] [DecidableEq File] {t : ℕ} (ht : 0 < t) (B : ℕ) (u : User) :
    Fintype.card (mnCacheType User File t B u) =
      2 ^ (B * Fintype.card File * (Fintype.card User - 1).choose (t - 1)) := by
  have hflt_eq :
      ((Finset.univ : Finset User).powersetCard t).filter (u ∈ ·) =
        ((Finset.univ : Finset User).powersetCard t).filter ({u} ⊆ ·) := by
    ext T; simp only [Finset.mem_filter, Finset.singleton_subset_iff]
  have hsub_card :
      (((Finset.univ : Finset User).powersetCard t).filter (u ∈ ·)).card =
        (Fintype.card User - 1).choose (t - 1) := by
    rw [hflt_eq, Finset.card_filter_powersetCard_subset {u} Finset.univ t
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ u))
      (by rw [Finset.card_singleton]; exact ht)]
    simp
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card 2, Fintype.card_fin,
    Fintype.card_coe, hsub_card, ← pow_mul, ← pow_mul]
  ring_nf

/-- Exact memory identity $\log |\mathcal{Z}_u| = \frac{t N}{K} \log |\mathcal{W}|$ for all
`t ≤ Fintype.card User` and `u : User`. -/
theorem mnCacheType_log_card {User File : Type*} [Fintype User] [DecidableEq User]
    [Fintype File] [DecidableEq File] {t B : ℕ} (ht : t ≤ Fintype.card User) (u : User) :
    Real.log (Fintype.card (mnCacheType User File t B u) : ℝ) =
      ((t : ℝ) * (Fintype.card File : ℝ) / (Fintype.card User : ℝ)) *
        Real.log (Fintype.card (mnFileWord User t B) : ℝ) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [mnCacheType_card_zero, Nat.cast_one, Real.log_one, Nat.cast_zero, zero_mul, zero_div,
      zero_mul]
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    have hK_pos : 0 < Fintype.card User := ht_pos.trans_le ht
    have hK_ne : (Fintype.card User : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    rw [mnCacheType_card_of_pos User File ht_pos B u, mnFileWord_card]
    push_cast; rw [Real.log_pow, Real.log_pow]; push_cast
    have hbinom :
        Fintype.card User * (Fintype.card User - 1).choose (t - 1) =
          (Fintype.card User).choose t * t := by
      have h := Nat.add_one_mul_choose_eq (Fintype.card User - 1) (t - 1)
      rwa [Nat.sub_add_cancel hK_pos, Nat.sub_add_cancel ht_pos] at h
    have hbinom_r :
        (Fintype.card User : ℝ) * (((Fintype.card User - 1).choose (t - 1) : ℕ) : ℝ) =
          ((Fintype.card User).choose t : ℝ) * (t : ℝ) := by exact_mod_cast hbinom
    field_simp [hK_ne]
    linear_combination ((B : ℝ) * (Fintype.card File : ℝ)) * hbinom_r

end Placement

/-! ### Leader-set selection and coded XOR packets -/

section Delivery

section
variable {User File : Type*} [Fintype User] [DecidableEq File]

/-- Chosen leader user $\ell_f \in \mathcal{U}$ requesting file `f`, for each demanded file
`f ∈ Finset.univ.image d`. -/
noncomputable def mnLeader (d : User → File) (f : File) (hf : f ∈ Finset.univ.image d) : User :=
  (Finset.mem_image.mp hf).choose

/-- Every chosen leader `mnLeader d f hf` requests file `f`. -/
lemma demand_mnLeader (d : User → File) (f : File) (hf : f ∈ Finset.univ.image d) :
    d (mnLeader d f hf) = f := (Finset.mem_image.mp hf).choose_spec.2

end

section
variable {User File : Type*} [Fintype User] [DecidableEq User] [DecidableEq File]

/-- Leader subset $L(\vec{d}) \subseteq \mathcal{U}$ consisting of one chosen user per distinct
demanded file in `Finset.univ.image d`. -/
@[expose] noncomputable def mnLeaderSet (d : User → File) : Finset User :=
  (Finset.univ.image d).attach.image fun f ↦ mnLeader d f.val f.property

/-- Definitional unfolding of `PaperLib.InformationTheory.mnLeaderSet`. -/
lemma mnLeaderSet_def (d : User → File) :
    mnLeaderSet d = (Finset.univ.image d).attach.image fun f ↦ mnLeader d f.val f.property := rfl

/-- Each file leader `mnLeader d f hf` belongs to `mnLeaderSet d`. -/
@[simp]
lemma mnLeader_mem_mnLeaderSet (d : User → File) (f : File) (hf : f ∈ Finset.univ.image d) :
    mnLeader d f hf ∈ mnLeaderSet d :=
  Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩

/-- `d` restricts to an injective map on `mnLeaderSet d`. -/
theorem mnLeaderSet_injOn (d : User → File) : Set.InjOn d (mnLeaderSet d : Set User) := by
  intro u hu v hv huv
  rcases Finset.mem_image.mp hu with ⟨⟨f₁, hf₁⟩, _, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨⟨f₂, hf₂⟩, _, rfl⟩
  have hf_eq : f₁ = f₂ := by simpa only [demand_mnLeader] using huv
  subst hf_eq; rfl

/-- The image of `mnLeaderSet d` under `d` equals the full set of demanded files
`Finset.univ.image d`. -/
@[simp, grind =]
theorem mnLeaderSet_image (d : User → File) :
    (mnLeaderSet d).image d = Finset.univ.image d := by
  ext f; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨l, _, h⟩ ↦ ⟨l, h⟩, fun ⟨u, hu⟩ ↦ ⟨mnLeader d f (Finset.mem_image.mpr
    ⟨u, Finset.mem_univ u, hu⟩), mnLeader_mem_mnLeaderSet d f _, demand_mnLeader d f _⟩⟩

/-- The leader subset `mnLeaderSet d` has the exact same cardinality as the set of distinct
requested files `Finset.univ.image d`. -/
theorem mnLeaderSet_card (d : User → File) :
    (mnLeaderSet d).card = (Finset.univ.image d).card := by
  rw [← mnLeaderSet_image d, Finset.card_image_of_injOn (mnLeaderSet_injOn d)]

/-- Every user `u` has a leader `l ∈ mnLeaderSet d` requesting the same file `d l = d u`. -/
theorem exists_mem_mnLeaderSet_eq (d : User → File) (u : User) :
    ∃ l ∈ mnLeaderSet d, d l = d u :=
  ⟨mnLeader d (d u) (Finset.mem_image_of_mem d (Finset.mem_univ u)),
    mnLeader_mem_mnLeaderSet d (d u) _, demand_mnLeader d (d u) _⟩

end

section
variable {User File : Type*} [Fintype User] [DecidableEq User]

/-- Coded XOR packet $Y_S(w) = \bigoplus_{u \in S} w_{d_u, S \setminus \{u\}}$ in $\mathbb{F}_2^B$
associated to a `(t + 1)`-element user subset `S`. -/
@[expose] def mnXorPacket {t B : ℕ} (d : User → File) (w : File → mnFileWord User t B)
    (S : Finset User) (hS : S.card = t + 1) : Fin B → ZMod 2 :=
  ∑ u ∈ S.attach,
    w (d u.val) ⟨S.erase u.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem u.property, hS]; omega⟩⟩

/-- Definitional unfolding of `PaperLib.InformationTheory.mnXorPacket`. -/
lemma mnXorPacket_def {t B : ℕ} (d : User → File) (w : File → mnFileWord User t B)
    (S : Finset User) (hS : S.card = t + 1) :
    mnXorPacket d w S hS =
      ∑ u ∈ S.attach,
        w (d u.val) ⟨S.erase u.val, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem u.property, hS]; omega⟩⟩ := rfl

/-- Splitting off an inserted element `u ∉ T` from `mnXorPacket d w (insert u T) hS`. -/
lemma mnXorPacket_insert {t B : ℕ} (d : User → File) (w : File → mnFileWord User t B)
    {u : User} {T : Finset User} (hu : u ∉ T) (hT : T.card = t)
    (hS : (insert u T).card = t + 1 := by rw [Finset.card_insert_of_notMem hu, hT]) :
    mnXorPacket d w (insert u T) hS =
      w (d u) ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩⟩ +
        ∑ v ∈ T.attach,
          w (d v.val) ⟨(insert u T).erase v.val, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by
              have hvS : v.val ∈ insert u T := Finset.mem_insert_of_mem v.property
              rw [Finset.card_erase_of_mem hvS, hS]; omega⟩⟩ := by
  rw [mnXorPacket_def]
  let g : User → (Fin B → ZMod 2) := fun x ↦
    if hx : x ∈ insert u T then
      w (d x) ⟨(insert u T).erase x, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hx, hS]; omega⟩⟩
    else 0
  have h1 :
      (∑ x ∈ (insert u T).attach,
        w (d x.val) ⟨(insert u T).erase x.val, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem x.property, hS]; omega⟩⟩) =
      ∑ x ∈ insert u T, g x := by
    rw [← Finset.sum_attach (insert u T) g]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp only [g]; rw [dite_eq_left x.property]
  have hhead : g u = w (d u) ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩⟩ := by
    dsimp only [g]; rw [dite_eq_left (Finset.mem_insert_self u T)]
    congr 1; exact Subtype.ext (Finset.erase_insert hu)
  have htail : ∑ v ∈ T, g v =
      ∑ v ∈ T.attach,
        w (d v.val) ⟨(insert u T).erase v.val, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by
            have hvS : v.val ∈ insert u T := Finset.mem_insert_of_mem v.property
            rw [Finset.card_erase_of_mem hvS, hS]; omega⟩⟩ := by
    rw [← Finset.sum_attach T g]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [g]; rw [dite_eq_left (Finset.mem_insert_of_mem v.property)]
  rw [h1, Finset.sum_insert hu, hhead, htail]

end

section
variable {User File : Type*} [Fintype User] [DecidableEq User] [DecidableEq File]

/-- Broadcast message alphabet $\mathcal{M}_{\vec{d}}$ consisting of coded XOR packets for
`(t + 1)`-subsets meeting the leader subset `mnLeaderSet d`. -/
abbrev mnMsgType (t B : ℕ) (d : User → File) : Type _ :=
  ↥(((Finset.univ : Finset User).powersetCard (t + 1)).filter
    (fun S ↦ (S ∩ mnLeaderSet d).Nonempty)) → (Fin B → ZMod 2)

/-- Delivery map $\psi_{\vec{d}}(w)$ broadcasting all coded packets `mnXorPacket d w S` whose
`(t + 1)`-subset `S` intersects `mnLeaderSet d`. -/
@[expose] noncomputable def mnDeliver (t B : ℕ) (d : User → File)
    (w : File → mnFileWord User t B) :
    mnMsgType t B d :=
  fun S ↦ mnXorPacket d w S.val (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.property).1).2

/-- Definitional unfolding of `PaperLib.InformationTheory.mnDeliver`. -/
lemma mnDeliver_def (t B : ℕ) (d : User → File) (w : File → mnFileWord User t B) :
    mnDeliver t B d w = fun S ↦
      mnXorPacket d w S.val (Finset.mem_powersetCard.mp
          (Finset.mem_filter.mp S.property).1).2 := rfl

/-- Evaluation of `PaperLib.InformationTheory.mnDeliver` at an indexed leader-meeting
`(t + 1)`-subset. -/
@[simp, grind =]
lemma mnDeliver_apply (t B : ℕ) (d : User → File) (w : File → mnFileWord User t B)
    (S : ↥(((Finset.univ : Finset User).powersetCard (t + 1)).filter
      (fun S ↦ (S ∩ mnLeaderSet d).Nonempty))) :
    mnDeliver t B d w S =
      mnXorPacket d w S.val (Finset.mem_powersetCard.mp
          (Finset.mem_filter.mp S.property).1).2 := rfl

end

end Delivery

/-! ### Redundant-demand XOR cancellation and zero-error decoding -/

section CancellationAndDecoding

private lemma sum_card_filter_demand {User File : Type*} [DecidableEq File]
    (d : User → File) (S : Finset User) :
    ∑ f ∈ S.image d, (S.filter fun u ↦ d u = f).card = S.card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1; ext u
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hu, _⟩ ↦ hu, fun hu ↦ ⟨d u, ⟨u, hu, rfl⟩, hu, rfl⟩⟩
  · intro f₁ _ f₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

section
variable {User File : Type*} [Fintype User] [DecidableEq User] [DecidableEq File]

/-- Leader-augmented demand fiber $A_f = S_f \cup \{\ell_f\}$ for a file `f ∈ S.image d`
(empty for `f ∉ S.image d`), used in the redundant-demand cancellation family `mnCancelFamily`. -/
noncomputable def mnBlock (d : User → File) (S : Finset User) (f : File) : Finset User :=
  if hf : f ∈ S.image d then
    insert (mnLeader d f (Finset.mem_image.mpr (by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hf
      exact ⟨u, Finset.mem_univ u, rfl⟩))) (S.filter fun u ↦ d u = f)
  else ∅

private lemma mnBlock_demand_eq {d : User → File} {S : Finset User} {f : File} {x : User}
    (hx : x ∈ mnBlock d S f) : d x = f := by
  dsimp only [mnBlock] at hx; split_ifs at hx with hf
  · rcases Finset.mem_insert.mp hx with rfl | hx_flt
    · exact demand_mnLeader d f _
    · exact (Finset.mem_filter.mp hx_flt).2
  · simp at hx

private lemma mnBlock_pairwiseDisjoint (d : User → File) (S : Finset User) :
    ((S.image d : Finset File) : Set File).PairwiseDisjoint (mnBlock d S) := by
  intro f₁ _ f₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂; exact hne ((mnBlock_demand_eq hx₁).symm.trans (mnBlock_demand_eq hx₂))

private lemma mnBlock_card_of_disjoint {d : User → File} {S : Finset User}
    (hDisj : Disjoint S (mnLeaderSet d)) {f : File} (hf : f ∈ S.image d) :
    (mnBlock d S f).card = (S.filter fun u ↦ d u = f).card + 1 := by
  dsimp only [mnBlock]; rw [dite_eq_left hf]
  refine Finset.card_insert_of_notMem fun hmem ↦ ?_
  exact Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hmem).1
    (mnLeader_mem_mnLeaderSet d f _)

/-- Cancellation family $\mathcal{C}_S$ of $(t + 1)$-subsets replacing zero or more users in
`S` with the corresponding file leaders from `mnLeaderSet d` while preserving the file-demand
profile `f ↦ |(S' ∩ A_f)| = |S_f|`. -/
@[expose] noncomputable def mnCancelFamily (d : User → File) (S : Finset User) :
    Finset (Finset User) :=
  ((S.image d).biUnion (mnBlock d S)).powerset.filter fun S' ↦
    ∀ f ∈ S.image d, (S' ∩ mnBlock d S f).card = (S.filter fun u ↦ d u = f).card

/-- Definitional unfolding of `PaperLib.InformationTheory.mnCancelFamily`. -/
lemma mnCancelFamily_def (d : User → File) (S : Finset User) :
    mnCancelFamily d S = ((S.image d).biUnion (mnBlock d S)).powerset.filter fun S' ↦
      ∀ f ∈ S.image d, (S' ∩ mnBlock d S f).card = (S.filter fun u ↦ d u = f).card := rfl

private lemma subset_biUnion_mnBlock_of_mem {d : User → File} {S S' : Finset User}
    (hS' : S' ∈ mnCancelFamily d S) : S' ⊆ (S.image d).biUnion (mnBlock d S) :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1

private lemma mnCancelFamily_inter_card {d : User → File} {S S' : Finset User}
    (hS' : S' ∈ mnCancelFamily d S) {f : File} (hf : f ∈ S.image d) :
    (S' ∩ mnBlock d S f).card = (S.filter fun u ↦ d u = f).card :=
  (Finset.mem_filter.mp hS').2 f hf

/-- The subset `S` belongs to `mnCancelFamily d S` whenever `Disjoint S (mnLeaderSet d)`. -/
theorem mem_mnCancelFamily_self {d : User → File} {S : Finset User}
    (hDisj : Disjoint S (mnLeaderSet d)) :
    S ∈ mnCancelFamily d S := by
  rw [mnCancelFamily_def, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun u hu ↦ Finset.mem_biUnion.mpr ⟨d u, Finset.mem_image_of_mem d hu, ?_⟩, ?_⟩
  · dsimp only [mnBlock]; rw [dite_eq_left (Finset.mem_image_of_mem d hu)]
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu, rfl⟩)
  · intro f hf
    have hinter : S ∩ mnBlock d S f = S.filter (fun u ↦ d u = f) := by
      ext u; dsimp only [mnBlock]
      rw [dite_eq_left hf, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter]
      refine ⟨?_, fun ⟨huS, hdu⟩ ↦ ⟨huS, Or.inr ⟨huS, hdu⟩⟩⟩
      rintro ⟨huS, rfl | ⟨_, hdu⟩⟩
      · exact False.elim (Finset.disjoint_left.mp hDisj huS (mnLeader_mem_mnLeaderSet d f _))
      · exact ⟨huS, hdu⟩
    rw [hinter]

private lemma card_eq_sum_inter_mnBlock {d : User → File} {S S' : Finset User}
    (hsub : S' ⊆ (S.image d).biUnion (mnBlock d S)) :
    S'.card = ∑ f ∈ S.image d, (S' ∩ mnBlock d S f).card := by
  have heq : S' = (S.image d).biUnion (fun f ↦ S' ∩ mnBlock d S f) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hx ↦ let ⟨f, hf, hxf⟩ := Finset.mem_biUnion.mp (hsub hx); ⟨f, hf, hx, hxf⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hpw : ((S.image d : Finset File) : Set File).PairwiseDisjoint
      (fun f ↦ S' ∩ mnBlock d S f) := fun f₁ hf₁ f₂ hf₂ hne ↦
    (mnBlock_pairwiseDisjoint d S hf₁ hf₂ hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  conv_lhs => rw [heq]
  exact Finset.card_biUnion hpw

/-- Every subset `S' ∈ mnCancelFamily d S` has the same cardinality `t + 1` as `S`. -/
theorem mnCancelFamily_card {t : ℕ} {d : User → File} {S S' : Finset User}
    (hS : S.card = t + 1) (hS' : S' ∈ mnCancelFamily d S) :
    S'.card = t + 1 := by
  rw [card_eq_sum_inter_mnBlock (subset_biUnion_mnBlock_of_mem hS')]
  calc
    ∑ f ∈ S.image d, (S' ∩ mnBlock d S f).card
      = ∑ f ∈ S.image d, (S.filter fun u ↦ d u = f).card :=
        Finset.sum_congr rfl fun f hf ↦ mnCancelFamily_inter_card hS' hf
    _ = S.card := sum_card_filter_demand d S
    _ = t + 1 := hS

/-- Every proper cancellation partner `S' ∈ (mnCancelFamily d S).erase S` meets `mnLeaderSet d`. -/
theorem mnCancelFamily_erase_inter_nonempty {d : User → File} {S S' : Finset User}
    (hS' : S' ∈ (mnCancelFamily d S).erase S) :
    (S' ∩ mnLeaderSet d).Nonempty := by
  by_contra hnot
  have hDisj' : Disjoint S' (mnLeaderSet d) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
  have hmem := Finset.mem_of_mem_erase hS'
  have hsub : S' ⊆ S := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := Finset.mem_biUnion.mp (subset_biUnion_mnBlock_of_mem hmem hx)
    dsimp only [mnBlock] at hxf; rw [dite_eq_left hf] at hxf
    rcases Finset.mem_insert.mp hxf with rfl | hflt
    · exact False.elim (Finset.disjoint_left.mp hDisj' hx (mnLeader_mem_mnLeaderSet d f _))
    · exact (Finset.mem_filter.mp hflt).1
  have hcard : S'.card = S.card := by
    rw [card_eq_sum_inter_mnBlock (subset_biUnion_mnBlock_of_mem hmem),
      ← sum_card_filter_demand d S]
    exact Finset.sum_congr rfl fun f hf ↦ mnCancelFamily_inter_card hmem hf
  exact Finset.ne_of_mem_erase hS' (Finset.eq_of_subset_of_card_le hsub hcard.ge)

private lemma mnCancelFamily_fiber_pair {t : ℕ} {d : User → File} {S : Finset User}
    (hDisj : Disjoint S (mnLeaderSet d))
    {T : Finset User} (hT : T ∈ ((S.image d).biUnion (mnBlock d S)).powersetCard t) :
    let U := (S.image d).biUnion (mnBlock d S)
    let cand := U.filter fun x ↦ x ∉ T ∧ insert x T ∈ mnCancelFamily d S
    cand = ∅ ∨ ∃ f₀ ∈ S.image d, cand = mnBlock d S f₀ \ T ∧ cand.card = 2 := by
  intro U cand
  by_cases hemp : cand = ∅
  · exact Or.inl hemp
  · right
    obtain ⟨x₀, hx₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    obtain ⟨hx₀_U, hx₀_nT, hx₀_C⟩ := Finset.mem_filter.mp hx₀
    obtain ⟨f₀, hf₀, hx₀_blk⟩ := Finset.mem_biUnion.mp hx₀_U
    have hT_sub_U : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
    have h_other : ∀ f ∈ S.image d, f ≠ f₀ →
        (T ∩ mnBlock d S f).card = (S.filter fun u ↦ d u = f).card := by
      intro f hf hne
      rw [← finset_inter_insert_of_notMem (fun hm ↦
        hne ((mnBlock_demand_eq hm).symm.trans (mnBlock_demand_eq hx₀_blk)))]
      exact mnCancelFamily_inter_card hx₀_C hf
    have hf₀_card : (T ∩ mnBlock d S f₀).card + 1 = (S.filter fun u ↦ d u = f₀).card := by
      rw [← Finset.card_insert_of_notMem (fun hm ↦ hx₀_nT (Finset.mem_inter.mp hm).1),
        ← finset_inter_insert_of_mem hx₀_blk]
      exact mnCancelFamily_inter_card hx₀_C hf₀
    have hcand_eq : cand = mnBlock d S f₀ \ T := by
      ext y; simp only [cand, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hyU, hy_nT, hy_C⟩
        obtain ⟨f, hf, hy_blk⟩ := Finset.mem_biUnion.mp hyU
        by_cases hff₀ : f = f₀
        · subst hff₀; exact ⟨hy_blk, hy_nT⟩
        · have hcard_eq := mnCancelFamily_inter_card hy_C hf
          rw [finset_inter_insert_of_mem hy_blk, Finset.card_insert_of_notMem
            (fun hm ↦ hy_nT (Finset.mem_inter.mp hm).1), h_other f hf hff₀] at hcard_eq
          omega
      · rintro ⟨hy_blk, hy_nT⟩
        refine ⟨Finset.mem_biUnion.mpr ⟨f₀, hf₀, hy_blk⟩, hy_nT, ?_⟩
        rw [mnCancelFamily_def, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset (Finset.mem_biUnion.mpr ⟨f₀, hf₀, hy_blk⟩) hT_sub_U, ?_⟩
        intro f hf
        by_cases hff₀ : f = f₀
        · subst hff₀
          rw [finset_inter_insert_of_mem hy_blk,
            Finset.card_insert_of_notMem (fun hm ↦ hy_nT (Finset.mem_inter.mp hm).1)]
          exact hf₀_card
        · rw [finset_inter_insert_of_notMem (fun hm ↦
            hff₀ ((mnBlock_demand_eq hm).symm.trans (mnBlock_demand_eq hy_blk)))]
          exact h_other f hf hff₀
    refine ⟨f₀, hf₀, hcand_eq, ?_⟩
    have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := mnBlock d S f₀))
    rw [hcand_eq, Finset.card_sdiff]
    rw [mnBlock_card_of_disjoint hDisj hf₀, ← hf₀_card] at hle ⊢
    omega

/-- Total XOR sum of `mnXorPacket` over the entire cancellation family `mnCancelFamily d S`
vanishes identically in `Fin B → ZMod 2`. -/
theorem mnXorPacket_cancelFamily_sum_eq_zero {t B : ℕ} (d : User → File)
    (w : File → mnFileWord User t B) {S : Finset User} (hS : S.card = t + 1)
    (hDisj : Disjoint S (mnLeaderSet d)) :
    ∑ S' ∈ (mnCancelFamily d S).attach,
      mnXorPacket d w S'.val (mnCancelFamily_card hS S'.property) = 0 := by
  let U : Finset User := (S.image d).biUnion (mnBlock d S)
  let LhsIdx := (S' : ↥(mnCancelFamily d S)) × ↥S'.val
  let RhsIdx := (T : ↥(U.powersetCard t)) ×
    { x : User // x ∈ U ∧ x ∉ T.val ∧ insert x T.val ∈ mnCancelFamily d S }
  let e : LhsIdx ≃ RhsIdx :=
    { toFun := fun ⟨S', x⟩ ↦
        ⟨⟨S'.val.erase x.val, Finset.mem_powersetCard.mpr
          ⟨(Finset.erase_subset x.val S'.val).trans (subset_biUnion_mnBlock_of_mem S'.property),
           by rw [Finset.card_erase_of_mem x.property, mnCancelFamily_card hS S'.property]; omega⟩⟩,
         ⟨x.val, subset_biUnion_mnBlock_of_mem S'.property x.property, Finset.notMem_erase x.val
             S'.val,
          by rw [Finset.insert_erase x.property]; exact S'.property⟩⟩
      invFun := fun ⟨T, x⟩ ↦ ⟨⟨insert x.val T.val, x.property.2.2⟩, ⟨x.val, Finset.mem_insert_self
          x.val T.val⟩⟩
      left_inv := fun ⟨S', x⟩ ↦ by
        have h1 : insert x.val (S'.val.erase x.val) = S'.val := Finset.insert_erase x.property
        exact Sigma.ext (Subtype.ext h1)
          (subtype_heq (congrArg (fun (A : Finset User) y ↦ y ∈ A) h1) rfl)
      right_inv := fun ⟨T, x⟩ ↦ by
        have h1 : (insert x.val T.val).erase x.val = T.val := Finset.erase_insert x.property.2.1
        exact Sigma.ext (Subtype.ext h1) (subtype_heq (congrArg
          (fun (A : Finset User) y ↦ y ∈ U ∧ y ∉ A ∧ insert y A ∈ mnCancelFamily d S) h1) rfl) }
  have hlhs_eq :
      (∑ S' ∈ (mnCancelFamily d S).attach,
        mnXorPacket d w S'.val (mnCancelFamily_card hS S'.property)) =
      ∑ q : RhsIdx,
        w (d q.2.val) ⟨q.1.val, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp q.1.property).2⟩⟩ := by
    calc (∑ S' : ↥(mnCancelFamily d S), mnXorPacket d w S'.val (mnCancelFamily_card hS S'.property))
        = ∑ p : LhsIdx, w (d p.2.val) ⟨p.1.val.erase p.2.val, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by
              rw [Finset.card_erase_of_mem p.2.property, mnCancelFamily_card hS p.1.property];
                  omega⟩⟩ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun S' _ ↦ ?_; rw [mnXorPacket_def]; rfl
      _ = _ := Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hlhs_eq, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  let cand : Finset User := U.filter fun x ↦ x ∉ T.val ∧ insert x T.val ∈ mnCancelFamily d S
  have hfiber :
      (∑ x : { x : User // x ∈ U ∧ x ∉ T.val ∧ insert x T.val ∈ mnCancelFamily d S },
        w (d x.val) ⟨T.val, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp T.property).2⟩⟩) =
      ∑ x ∈ cand, w (d x) ⟨T.val, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp T.property).2⟩⟩ := by
    rw [← Finset.sum_coe_sort cand]
    exact Fintype.sum_equiv
      ⟨fun x ↦ ⟨x.val, Finset.mem_filter.mpr x.property⟩, fun x ↦ ⟨x.val, Finset.mem_filter.mp
          x.property⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
  rw [hfiber]
  rcases mnCancelFamily_fiber_pair hDisj T.property with hemp | ⟨f₀, _, hcand_eq, hcard2⟩
  · change ∑ x ∈ cand, _ = 0; rw [show cand = ∅ from hemp, Finset.sum_empty]
  · obtain ⟨x₁, x₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
    have hcand_eq' : cand = mnBlock d S f₀ \ T.val := hcand_eq
    have hpair' : cand = {x₁, x₂} := hpair
    have hx₁ : x₁ ∈ mnBlock d S f₀ :=
      (Finset.mem_sdiff.mp (hcand_eq' ▸ hpair' ▸ Finset.mem_insert_self _ _)).1
    have hx₂ : x₂ ∈ mnBlock d S f₀ := (Finset.mem_sdiff.mp
      (hcand_eq' ▸ hpair' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    rw [hpair', Finset.sum_pair hne, mnBlock_demand_eq hx₁, mnBlock_demand_eq hx₂]
    exact zmod2_word_add_self _

/-- **Redundant-demand XOR cancellation**: for any `(t + 1)`-subset `S` disjoint from
`mnLeaderSet d`, the packet `mnXorPacket d w S` equals the XOR sum of `mnXorPacket d w S'` over
`S' ∈ (mnCancelFamily d S).erase S`, every element of which intersects `mnLeaderSet d`. -/
theorem mnXorPacket_eq_sum_leader_intersect {t B : ℕ} (d : User → File)
    (w : File → mnFileWord User t B) {S : Finset User} (hS : S.card = t + 1)
    (hDisj : Disjoint S (mnLeaderSet d)) :
    mnXorPacket d w S hS =
      ∑ S' ∈ ((mnCancelFamily d S).erase S).attach,
        mnXorPacket d w S'.val (mnCancelFamily_card hS (Finset.mem_of_mem_erase S'.property)) := by
  have hzero := mnXorPacket_cancelFamily_sum_eq_zero d w hS hDisj
  have hmem : S ∈ mnCancelFamily d S := mem_mnCancelFamily_self hDisj
  let f : Finset User → (Fin B → ZMod 2) := fun S' ↦
    if h : S' ∈ mnCancelFamily d S then mnXorPacket d w S' (mnCancelFamily_card hS h) else 0
  have hsum1 :
      (∑ S' ∈ (mnCancelFamily d S).attach,
        mnXorPacket d w S'.val (mnCancelFamily_card hS S'.property)) =
            ∑ S' ∈ mnCancelFamily d S, f S' := by
    rw [← Finset.sum_attach (mnCancelFamily d S) f]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_; dsimp only [f]; rw [dite_eq_left S'.property]
  have hsum2 :
      (∑ S' ∈ ((mnCancelFamily d S).erase S).attach,
        mnXorPacket d w S'.val (mnCancelFamily_card hS (Finset.mem_of_mem_erase S'.property))) =
      ∑ S' ∈ (mnCancelFamily d S).erase S, f S' := by
    rw [← Finset.sum_attach ((mnCancelFamily d S).erase S) f]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    dsimp only [f]; rw [dite_eq_left (Finset.mem_of_mem_erase S'.property)]
  rw [hsum1, ← Finset.add_sum_erase (mnCancelFamily d S) f hmem] at hzero
  rw [show f S = mnXorPacket d w S hS from dite_eq_left hmem, ← hsum2] at hzero
  exact zmod2_word_eq_of_add_eq_zero hzero

/-- Reconstructing any coded packet `Y_S` from the broadcast message `msg : mnMsgType t B d`,
reading directly when `S` meets `mnLeaderSet d` and applying redundant-demand cancellation
otherwise. -/
noncomputable def mnReconstructPacket {t B : ℕ} (d : User → File) (msg : mnMsgType t B d)
    (S : Finset User) (hS : S.card = t + 1) : Fin B → ZMod 2 :=
  if hL : (S ∩ mnLeaderSet d).Nonempty then
    msg ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩, hL⟩⟩
  else
    ∑ S' ∈ ((mnCancelFamily d S).erase S).attach,
      msg ⟨S'.val, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ S'.val, mnCancelFamily_card hS (Finset.mem_of_mem_erase S'.property)⟩,
         mnCancelFamily_erase_inter_nonempty S'.property⟩⟩

/-- Packet reconstruction on `mnDeliver t B d w` recovers `mnXorPacket d w S hS` for every
`(t + 1)`-subset `S`. -/
theorem mnReconstructPacket_deliver {t B : ℕ} (d : User → File) (w : File → mnFileWord User t B)
    (S : Finset User) (hS : S.card = t + 1) :
    mnReconstructPacket d (mnDeliver t B d w) S hS = mnXorPacket d w S hS := by
  dsimp only [mnReconstructPacket]
  split_ifs with hL
  · rfl
  · have hDisj : Disjoint S (mnLeaderSet d) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hL)
    rw [mnXorPacket_eq_sum_leader_intersect d w hS hDisj]
    exact Finset.sum_congr rfl fun S' _ ↦ mnDeliver_apply t B d w _

/-- Decoding map $\chi_{\vec{d}, u}(z, \mathrm{msg})$ recovering user `u`'s requested file
`w (d u)` subfile-by-subfile from its local cache `z` and the broadcast `msg`. -/
noncomputable def mnDecode (t B : ℕ) (d : User → File) (u : User)
    (z : mnCacheType User File t B u) (msg : mnMsgType t B d) : mnFileWord User t B :=
  fun T ↦
    if hu : u ∈ T.val then
      z (d u) ⟨T.val, Finset.mem_filter.mpr ⟨T.property, hu⟩⟩
    else
      let S := insert u T.val
      have hTcard : T.val.card = t := (Finset.mem_powersetCard.mp T.property).2
      have hScard : S.card = t + 1 := by rw [Finset.card_insert_of_notMem hu, hTcard]
      mnReconstructPacket d msg S hScard +
        ∑ v ∈ T.val.attach,
          z (d v.val) ⟨S.erase v.val, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              have hvS : v.val ∈ S := Finset.mem_insert_of_mem v.property
              rw [Finset.card_erase_of_mem hvS, hScard]; omega⟩,
             Finset.mem_erase.mpr
               ⟨fun huv ↦ hu (huv ▸ v.property), Finset.mem_insert_self u T.val⟩⟩⟩

end

/-- Subfile decoding identity: for every missing subfile `T` (`u ∉ T.1`), `w (d u) T` equals the
XOR of `mnXorPacket d w (insert u T.1)` and the cached subfiles `w (d v) ((insert u T.1).erase v)`
for `v ∈ T.1`. -/
theorem mnDecode_missing_subfile {User File : Type*} [Fintype User] [DecidableEq User]
    {t B : ℕ} (d : User → File) (w : File → mnFileWord User t B) (u : User)
    (T : ↥((Finset.univ : Finset User).powersetCard t)) (hu : u ∉ T.val) :
    let hT : T.val.card = t := (Finset.mem_powersetCard.mp T.property).2
    let S := insert u T.val
    let hS : S.card = t + 1 := by rw [Finset.card_insert_of_notMem hu, hT]
    w (d u) T =
      mnXorPacket d w S hS +
        ∑ v ∈ T.val.attach,
          w (d v.val) ⟨S.erase v.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            have hvS : v.val ∈ S := Finset.mem_insert_of_mem v.property
            rw [Finset.card_erase_of_mem hvS, hS]; omega⟩⟩ := by
  intro hT S hS
  rw [mnXorPacket_insert d w hu hT hS, zmod2_word_add_cancel_right]

/-- **Zero-error recovery** for `mnDecode`: every user `u` recovers `w (d u)` exactly from
`mnPlace t B u w` and `mnDeliver t B d w` for every demand vector `d : User → File`. -/
theorem mnDecode_correct {User File : Type*} [Fintype User] [DecidableEq User]
    [DecidableEq File] (t B : ℕ) (d : User → File) (u : User)
    (w : File → mnFileWord User t B) :
    mnDecode t B d u (mnPlace t B u w) (mnDeliver t B d w) = w (d u) := by
  funext T
  dsimp only [mnDecode]
  split_ifs with hu
  · rw [mnPlace_apply]
  · rw [mnReconstructPacket_deliver]
    simp_rw [mnPlace_apply]
    exact (mnDecode_missing_subfile d w u T hu).symm

end CancellationAndDecoding

/-! ### Maddah-Ali--Niesen caching scheme and exact rates -/

section SchemeAndRates

/-- Centralized Maddah-Ali--Niesen coded caching scheme with Yu--Maddah-Ali--Avestimehr leader-set
redundant-demand cancellation on finite `User` and `File` types, normalized cache capacity
`M = t * |File| / |User|`, and full admissible demand set `Set.univ`. -/
@[expose] noncomputable def mnScheme (User File : Type*) [Fintype User] [DecidableEq User]
    [Fintype File] [DecidableEq File] (t B : ℕ) (ht : t ≤ Fintype.card User) :
    CachingScheme User File (mnFileWord User t B)
      ((t : ℝ) * (Fintype.card File : ℝ) / (Fintype.card User : ℝ)) where
  cacheType := mnCacheType User File t B
  instFintypeCache _ := inferInstance
  place := mnPlace t B
  cacheBound u := (mnCacheType_log_card ht u).le
  msgType := mnMsgType t B
  instFintypeMsg _ := inferInstance
  deliver := mnDeliver t B
  decode := mnDecode t B
  admissible := Set.univ
  correct d _ u w := mnDecode_correct t B d u w

section
variable (User File : Type*) [Fintype User] [DecidableEq User] [Fintype File] [DecidableEq File]

/-- The admissible demand set of `mnScheme` is `Set.univ`. -/
@[simp] lemma mnScheme_admissible (t B : ℕ) (ht : t ≤ Fintype.card User) :
    (mnScheme User File t B ht).admissible = Set.univ := rfl

/-- The local cache alphabet of `mnScheme` at user `u` is `mnCacheType User File t B u`. -/
@[simp] lemma mnScheme_cacheType (t B : ℕ) (ht : t ≤ Fintype.card User) (u : User) :
    (mnScheme User File t B ht).cacheType u = mnCacheType User File t B u := rfl

/-- The placement map of `mnScheme` is `mnPlace t B`. -/
@[simp] lemma mnScheme_place (t B : ℕ) (ht : t ≤ Fintype.card User) :
    (mnScheme User File t B ht).place = mnPlace t B := rfl

/-- The message alphabet of `mnScheme` at demand `d` is `mnMsgType t B d`. -/
@[simp] lemma mnScheme_msgType (t B : ℕ) (ht : t ≤ Fintype.card User) (d : User → File) :
    (mnScheme User File t B ht).msgType d = mnMsgType t B d := rfl

/-- The delivery map of `mnScheme` is `mnDeliver t B`. -/
@[simp] lemma mnScheme_deliver (t B : ℕ) (ht : t ≤ Fintype.card User) :
    (mnScheme User File t B ht).deliver = mnDeliver t B := rfl

/-- The decoding map of `mnScheme` is `mnDecode t B`. -/
@[simp] lemma mnScheme_decode (t B : ℕ) (ht : t ≤ Fintype.card User) :
    (mnScheme User File t B ht).decode = mnDecode t B := rfl

end

/-- Exact cardinality of the leader-filtered broadcast alphabet `mnMsgType t B d`:
`2 ^ (B * (K.choose (t + 1) - (K - m).choose (t + 1)))` where `K = Fintype.card User` and
`m = (Finset.univ.image d).card`. -/
theorem mnMsgType_card {User File : Type*} [Fintype User] [DecidableEq User] [DecidableEq File]
    (t B : ℕ) (d : User → File) :
    Fintype.card (mnMsgType t B d) =
      2 ^ (B * ((Fintype.card User).choose (t + 1) -
        (Fintype.card User - (Finset.univ.image d).card).choose (t + 1))) := by
  let P := (Finset.univ : Finset User).powersetCard (t + 1)
  let L := mnLeaderSet d
  have hneg : P.filter (fun S ↦ ¬ (S ∩ L).Nonempty) = (Finset.univ \ L).powersetCard (t + 1) := by
    ext S
    simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.not_nonempty_iff_eq_empty,
      ← Finset.disjoint_iff_inter_eq_empty, Finset.subset_sdiff]
    tauto
  have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun S ↦ (S ∩ L).Nonempty)
  have hP_card : P.card = (Fintype.card User).choose (t + 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hneg_card : (P.filter (fun S ↦ ¬ (S ∩ L).Nonempty)).card =
      (Fintype.card User - (Finset.univ.image d).card).choose (t + 1) := by
    rw [hneg, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ L),
      Finset.card_univ, mnLeaderSet_card]
  have hflt_card :
      (P.filter (fun S ↦ (S ∩ L).Nonempty)).card =
        (Fintype.card User).choose (t + 1) -
          (Fintype.card User - (Finset.univ.image d).card).choose (t + 1) := by omega
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card 2, Fintype.card_fin, Fintype.card_coe,
    hflt_card, ← pow_mul]

section
variable {User File : Type*} [Fintype User] [DecidableEq User] [Fintype File] [DecidableEq File]

/-- **Exact delivery rate** of `mnScheme` at demand `d`:
`((K.choose (t + 1) : ℝ) - ((K - m).choose (t + 1) : ℝ)) / (K.choose t : ℝ)` where
`K = Fintype.card User` and `m = (Finset.univ.image d).card`. -/
theorem mnScheme_rate {t B : ℕ} (ht : t ≤ Fintype.card User) (hB : 1 ≤ B) (d : User → File) :
    (mnScheme User File t B ht).rate d =
      (((Fintype.card User).choose (t + 1) : ℝ) -
        ((Fintype.card User - (Finset.univ.image d).card).choose (t + 1) : ℝ)) /
        ((Fintype.card User).choose t : ℝ) := by
  rw [CachingScheme.rate_def]
  change Real.log (Fintype.card (mnMsgType t B d) : ℝ) /
      Real.log (Fintype.card (mnFileWord User t B) : ℝ) = _
  rw [mnMsgType_card, mnFileWord_card]
  have hchoose_le :
      (Fintype.card User - (Finset.univ.image d).card).choose (t + 1) ≤
        (Fintype.card User).choose (t + 1) :=
    Nat.choose_le_choose (t + 1) (Nat.sub_le _ _)
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKt_ne : ((Fintype.card User).choose t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  push_cast
  rw [Real.log_pow, Real.log_pow]
  push_cast
  rw [Nat.cast_sub hchoose_le]
  field_simp [hB_ne, hKt_ne, hlog2_ne]

/-- Compatibility of `mnScheme.rate d` with `PaperLib.InformationTheory.continuousMNRate`. -/
theorem mnScheme_rate_eq_continuousMNRate [Nonempty User] {t B : ℕ}
    (ht : t ≤ Fintype.card User) (hB : 1 ≤ B) (d : User → File) :
    (mnScheme User File t B ht).rate d =
      continuousMNRate (Fintype.card User : ℝ) ((Finset.univ.image d).card : ℝ) (t : ℝ) := by
  have hmK : (Finset.univ.image d).card ≤ Fintype.card User := by
    simpa [Finset.card_univ] using Finset.card_image_le (f := d) (s := Finset.univ)
  rw [mnScheme_rate ht hB d, continuousMNRate_natCast Fintype.card_pos hmK ht]

/-- **Exact peak rate** of `mnScheme` over all demand vectors `User → File` (assuming `File` is
nonempty), equal to
`((K.choose (t + 1) : ℝ) - ((K - min K N).choose (t + 1) : ℝ)) / (K.choose t : ℝ)`. -/
theorem mnScheme_peakRate [Nonempty File] {t B : ℕ}
    (ht : t ≤ Fintype.card User) (hB : 1 ≤ B) :
    (mnScheme User File t B ht).peakRate =
      (((Fintype.card User).choose (t + 1) : ℝ) -
        ((Fintype.card User - min (Fintype.card User) (Fintype.card File)).choose (t + 1) : ℝ)) /
        ((Fintype.card User).choose t : ℝ) := by
  let K := Fintype.card User
  let N := Fintype.card File
  let r₀ : ℝ :=
    ((K.choose (t + 1) : ℝ) - ((K - min K N).choose (t + 1) : ℝ)) / (K.choose t : ℝ)
  have hle : ∀ d : User → File, (mnScheme User File t B ht).rate d ≤ r₀ := by
    intro d
    rw [mnScheme_rate ht hB d]
    have hm_le_min : (Finset.univ.image d).card ≤ min K N :=
      le_min (by simpa [Finset.card_univ] using Finset.card_image_le (f := d) (s := Finset.univ))
        (by simpa [N] using (Finset.univ.image d).card_le_univ)
    have hch_le : ((K - min K N).choose (t + 1) : ℝ) ≤
        ((K - (Finset.univ.image d).card).choose (t + 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (t + 1) (Nat.sub_le_sub_left hm_le_min K)
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  let eU : User ≃ Fin K := Fintype.equivFin User
  let eF : File ≃ Fin N := Fintype.equivFin File
  have hN_pos : 0 < N := Fintype.card_pos
  let d₀ : User → File := fun u ↦
    eF.symm ⟨if (eU u).val < min K N then (eU u).val else 0, by split_ifs <;> omega⟩
  have hm₀ : (Finset.univ.image d₀).card = min K N := by
    let g : Fin (min K N) → File :=
        fun i ↦ eF.symm ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right K N)⟩
    have hg_inj : Function.Injective g := fun i j hij ↦
      Fin.ext (congrArg (Fin.val (n := N)) (eF.symm.injective hij))
    have himg : Finset.univ.image d₀ = Finset.univ.image g := by
      ext f; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨eU.symm ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left K N)⟩, ?_⟩⟩
      · rintro ⟨u, rfl⟩
        by_cases hu : (eU u).val < min K N
        · exact ⟨⟨(eU u).val, hu⟩, by dsimp only [d₀, g]; simp only [hu, ↓reduceIte]⟩
        · refine ⟨⟨0, lt_min (lt_of_le_of_lt (Nat.zero_le _) (eU u).isLt) hN_pos⟩, ?_⟩
          dsimp only [d₀, g]; simp only [hu, ↓reduceIte]
      · dsimp only [d₀, g] at hi ⊢; simp only [eU.apply_symm_apply, i.isLt, ↓reduceIte, hi]
    rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  have hd₀ : (mnScheme User File t B ht).rate d₀ = r₀ := by rw [mnScheme_rate ht hB d₀, hm₀]
  rw [CachingScheme.peakRate_def]
  refine le_antisymm (csSup_le ⟨r₀, ⟨d₀, Set.mem_univ d₀, hd₀⟩⟩ ?_) ?_
  · rintro r ⟨d, _, rfl⟩; exact hle d
  · exact le_csSup (Set.toFinite _).bddAbove ⟨d₀, Set.mem_univ d₀, hd₀⟩

/-- Compatibility of `mnScheme.peakRate` with `PaperLib.InformationTheory.continuousMNRate`. -/
theorem mnScheme_peakRate_eq_continuousMNRate [Nonempty User] [Nonempty File] {t B : ℕ}
    (ht : t ≤ Fintype.card User) (hB : 1 ≤ B) :
    (mnScheme User File t B ht).peakRate =
      continuousMNRate (Fintype.card User : ℝ)
        ((min (Fintype.card User) (Fintype.card File) : ℕ) : ℝ) (t : ℝ) := by
  rw [mnScheme_peakRate ht hB, continuousMNRate_natCast Fintype.card_pos (min_le_left _ _) ht]

/-- Simplified peak rate when `Fintype.card User ≤ Fintype.card File` ($K \le N$):
`peakRate = K.choose (t + 1) / K.choose t`. -/
theorem mnScheme_peakRate_of_le [Nonempty File] {t B : ℕ}
    (ht : t ≤ Fintype.card User) (hB : 1 ≤ B) (hKN : Fintype.card User ≤ Fintype.card File) :
    (mnScheme User File t B ht).peakRate =
      ((Fintype.card User).choose (t + 1) : ℝ) / ((Fintype.card User).choose t : ℝ) := by
  rw [mnScheme_peakRate ht hB, min_eq_left hKN, Nat.sub_self, Nat.choose_zero_succ, Nat.cast_zero,
    sub_zero]

/-- Closed-form peak rate `(K - t) / (t + 1)` whenever `Fintype.card User ≤ Fintype.card File`
($K \le N$). -/
theorem mnScheme_peakRate_eq_div [Nonempty File] {t B : ℕ}
    (ht : t ≤ Fintype.card User) (hB : 1 ≤ B) (hKN : Fintype.card User ≤ Fintype.card File) :
    (mnScheme User File t B ht).peakRate =
      ((Fintype.card User : ℝ) - (t : ℝ)) / ((t : ℝ) + 1) := by
  rw [mnScheme_peakRate_of_le ht hB hKN]
  have hid_r : ((Fintype.card User).choose (t + 1) : ℝ) * ((t : ℝ) + 1) =
      ((Fintype.card User : ℝ) - (t : ℝ)) * ((Fintype.card User).choose t : ℝ) := by
    rw [mul_comm ((Fintype.card User : ℝ) - (t : ℝ)), ← Nat.cast_sub ht]
    exact_mod_cast Nat.choose_succ_right_eq (Fintype.card User) t
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne') (by positivity)]
  exact hid_r

end

end SchemeAndRates

/-! ### Non-degenerate concrete witnesses -/

section Witnesses

/-- Concrete `(K = 4, N = 4, t = 2, B = 1)` Maddah-Ali--Niesen witness: file alphabet has
cardinality `64 ≥ 2` and `peakRate = 2 / 3`. -/
theorem mnScheme_four_four_two_peakRate :
    Fintype.card (mnFileWord (Fin 4) 2 1) = 64 ∧
      (mnScheme (Fin 4) (Fin 4) 2 1 (by decide)).peakRate = 2 / 3 := by
  refine ⟨by rw [mnFileWord_card, Fintype.card_fin]; decide, ?_⟩
  rw [mnScheme_peakRate_eq_div (by decide) (by decide) (by simp), Fintype.card_fin]; norm_num

/-- Concrete `(K = 3, N = 3, t = 1, B = 1)` redundant-demand witness: a constant demand vector
`fun _ ↦ 0` (`m = 1`) achieves delivery rate `2 / 3`, strictly below `peakRate = 1`. -/
theorem mnScheme_three_three_one_const_lt_peakRate :
    let S := mnScheme (Fin 3) (Fin 3) 1 1 (by decide)
    S.rate (fun _ ↦ (0 : Fin 3)) = 2 / 3 ∧
      S.rate id = 1 ∧ S.peakRate = 1 ∧ S.rate (fun _ ↦ (0 : Fin 3)) < S.peakRate := by
  intro S
  have hconst_img : (Finset.univ.image (fun _ : Fin 3 ↦ (0 : Fin 3))).card = 1 := by decide
  have hid_img : (Finset.univ.image (id : Fin 3 → Fin 3)).card = 3 := by decide
  have hconst : S.rate (fun _ ↦ (0 : Fin 3)) = 2 / 3 := by
    dsimp only [S]; rw [mnScheme_rate (by decide) (by decide) _, hconst_img, Fintype.card_fin]
    norm_num [Nat.choose]
  have hid : S.rate id = 1 := by
    dsimp only [S]; rw [mnScheme_rate (by decide) (by decide) _, hid_img, Fintype.card_fin]
    norm_num [Nat.choose]
  have hpeak : S.peakRate = 1 := by
    dsimp only [S]
    rw [mnScheme_peakRate_eq_div (by decide) (by decide) (by simp), Fintype.card_fin]; norm_num
  exact ⟨hconst, hid, hpeak, by rw [hconst, hpeak]; norm_num⟩

/-- Concrete `(K = 2, N = 2, t = 1, B = 1)` witness: `mnScheme` attains `peakRate = 1 / 2`,
matching the `homogeneous_cut_set_bound` at `s = 1`. -/
theorem mnScheme_two_two_one_tight :
    let S := mnScheme (Fin 2) (Fin 2) 1 1 (by decide)
    S.peakRate = 1 / 2 ∧
      (1 : ℝ) - (1 : ℝ) * (↑1 * ↑(Fintype.card (Fin 2)) / ↑(Fintype.card (Fin 2))) /
        ((2 / 1 : ℕ) : ℝ) = S.peakRate := by
  intro S
  have hpeak : S.peakRate = 1 / 2 := by
    dsimp only [S]
    rw [mnScheme_peakRate_eq_div (by decide) (by decide) (by simp), Fintype.card_fin]; norm_num
  have hcut := homogeneous_cut_set_bound (two_le_card_mnFileWord (by decide) (by decide)) S
    (mnScheme_admissible (Fin 2) (Fin 2) 1 1 (by decide)) (s := 1) (by decide) (by decide)
    (by decide)
  refine ⟨hpeak, ?_⟩
  rw [hpeak] at hcut ⊢; norm_num at hcut ⊢

end Witnesses

end PaperLib.InformationTheory
