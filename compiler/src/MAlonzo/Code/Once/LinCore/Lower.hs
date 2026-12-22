{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.Lower where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Char
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Once.Arith.SigOp.Compare
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Lower._.Sig
d_Sig_102 a0 a1 = ()
-- Once.LinCore.Lower._.Sig.info
d_info_684 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_684 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Lower._.Sig.sA
d_sA_686 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_686 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Lower._.Sig.sB
d_sB_688 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_688 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Lower.cmpOf
d_cmpOf_776 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.SigOp.Compare.T_CmpAt_8
d_cmpOf_776 v0
  = coe
      MAlonzo.Code.Once.Arith.SigOp.Compare.du_cmp'45'of_18
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_sem_118
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)))
-- Once.LinCore.Lower.opSig
d_opSig_782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.SigOp.Compare.T_CmpAt_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_opSig_782 ~v0 ~v1 v2 v3 = du_opSig_782 v2 v3
du_opSig_782 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.SigOp.Compare.T_CmpAt_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_opSig_782 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0))
             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
             (coe
                MAlonzo.Code.Once.Arith.SigOp.Compare.du_cmp'45'block'45'info_48
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Lower.inMem
d_inMem_792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
d_inMem_792 ~v0 ~v1 v2 v3 = du_inMem_792 v2 v3
du_inMem_792 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_inMem_792 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'43'__24 v7 v8
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.Lower.flatB
d_flatB_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_flatB_796 ~v0 ~v1 v2 = du_flatB_796 v2
du_flatB_796 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_flatB_796 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_flat_608 (coe v0)
-- Once.LinCore.Lower.Fam
d_Fam_798 a0 a1 = ()
data T_Fam_798 = C_fam'45'b_800 | C_fam'45'r_802 | C_fam'45'a_804
-- Once.LinCore.Lower.famC
d_famC_806 :: T_Fam_798 -> MAlonzo.Code.Agda.Builtin.Char.T_Char_6
d_famC_806 v0
  = case coe v0 of
      C_fam'45'b_800 -> coe 'b'
      C_fam'45'r_802 -> coe 'r'
      C_fam'45'a_804 -> coe 'a'
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Lower.nameF
d_nameF_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Fam_798 ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameF_808 ~v0 ~v1 v2 v3 = du_nameF_808 v2 v3
du_nameF_808 ::
  T_Fam_798 ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameF_808 v0 v1
  = coe
      MAlonzo.Code.Once.Spec.Name.C_canonical_12
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe ("once-lincore" :: Data.Text.Text))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Agda.Builtin.String.d_primStringFromList_14
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe d_famC_806 (coe v0))
                  (coe
                     MAlonzo.Code.Data.Nat.Show.du_charsInBase_64 (coe (10 :: Integer))
                     (coe v1))))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.Lower.nameOf
d_nameOf_814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameOf_814 ~v0 ~v1 = du_nameOf_814
du_nameOf_814 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameOf_814 = coe du_nameF_808 (coe C_fam'45'b_800)
-- Once.LinCore.Lower.nameR
d_nameR_816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameR_816 ~v0 ~v1 = du_nameR_816
du_nameR_816 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameR_816 = coe du_nameF_808 (coe C_fam'45'r_802)
-- Once.LinCore.Lower.nameA
d_nameA_818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameA_818 ~v0 ~v1 = du_nameA_818
du_nameA_818 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameA_818 = coe du_nameF_808 (coe C_fam'45'a_804)
-- Once.LinCore.Lower.jl
d_jl_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_jl_820 ~v0 ~v1 v2 v3 = du_jl_820 v2 v3
du_jl_820 ::
  Integer -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_jl_820 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Label.C_mkLabelId_20 (coe du_nameOf_814 v0)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe addInt (coe (1 :: Integer)) (coe v1))
-- Once.LinCore.Lower.tl
d_tl_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_tl_826 ~v0 ~v1 v2 = du_tl_826 v2
du_tl_826 :: Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_tl_826 v0
  = coe
      MAlonzo.Code.Once.CCC.Label.C_mkLabelId_20 (coe du_nameOf_814 v0)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe (0 :: Integer))
-- Once.LinCore.Lower.EntName
d_EntName_830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> ()
d_EntName_830 = erased
-- Once.LinCore.Lower.idx
d_idx_844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_idx_844 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_idx_844 v4 v5
du_idx_844 ::
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
du_idx_844 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v4
        -> coe (0 :: Integer)
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v4
        -> case coe v0 of
             (:) v5 v6
               -> coe
                    addInt (coe (1 :: Integer)) (coe du_idx_844 (coe v6) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Lower.lentW
d_lentW_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  AgdaAny ->
  [AgdaAny] ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer -> Integer
d_lentW_856 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 = du_lentW_856 v4 v5 v6 v7
du_lentW_856 ::
  [AgdaAny] ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer -> Integer
du_lentW_856 v0 v1 v2 v3
  = if coe v1
      then coe du_idx_844 (coe v0) (coe v2 erased)
      else coe v3
-- Once.LinCore.Lower.lentW-eq
d_lentW'45'eq_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  AgdaAny ->
  [AgdaAny] ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lentW'45'eq_880 = erased
