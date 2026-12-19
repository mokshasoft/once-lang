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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.Arith.SigOp.Compare
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.CoreOpt.Recognise.Tree._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.CoreOpt.Recognise.Tree._.LF
d_LF_72 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Tree._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Tree._.Sig
d_Sig_104 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Tree._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Recognise.Tree._.Sig.info
d_info_686 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_686 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Tree._.Sig.sA
d_sA_688 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_688 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Tree._.Sig.sB
d_sB_690 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_690 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Tree._.SV
d_SV_782 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Tree.TreeFold
d_TreeFold_840 a0 = ()
data T_TreeFold_840
  = C_tsum_846 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
               [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] |
    C_thgt_854 Integer
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 |
    C_tnode_860 (Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
                [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
-- Once.LinCore.CoreOpt.Recognise.Tree.layIn
d_layIn_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layIn_862 v0 v1 v2
  = let v3
          = coe
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
              (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)
              (coe v2) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
           -> coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                   (coe v2))
                (coe addInt (coe (1 :: Integer)) (coe v2))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v4
           -> coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                   (coe v2))
                (coe addInt (coe (1 :: Integer)) (coe v2))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v4 v5
           -> coe
                du_both_880 (coe v0) (coe v5)
                (coe d_layIn_862 (coe v0) (coe v4) (coe v2))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Tree._.both
d_both_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_880 v0 ~v1 v2 ~v3 v4 = du_both_880 v0 v2 v4
du_both_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_880 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe d_layIn_862 (coe v0) (coe v1) (coe v4))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe d_layIn_862 (coe v0) (coe v1) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Tree.kidsOf
d_kidsOf_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_890 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v4 v5
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_kidsOf_890 (coe v0) (coe v4) (coe v2))
                (coe
                   d_kidsOf_890 (coe v0) (coe v5)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe d_layIn_862 (coe v0) (coe v4) (coe v2))))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Tree.flatL
d_flatL_904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_flatL_904 ~v0 v1 = du_flatL_904 v1
du_flatL_904 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_flatL_904 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_flatL_904 (coe v2)) (coe du_flatL_904 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.layerOf
d_layerOf_914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_layerOf_914 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_flatL_904 (coe v4))
                          (coe
                             ltInt (coe (1 :: Integer))
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268
                                (d_kidsOf_890 (coe v0) (coe v4) (coe (0 :: Integer))))))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.has
d_has_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Bool
d_has_920 ~v0 v1 v2 = du_has_920 v1 v2
du_has_920 :: [Integer] -> Integer -> Bool
du_has_920 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe eqInt (coe v1))
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Tree.own
d_own_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_own_928 ~v0 v1 v2 v3 = du_own_928 v1 v2 v3
du_own_928 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_own_928 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v4 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_own_928 (coe v0) (coe v1) (coe v4))
                (coe du_own_928 (coe v0) (coe v1) (coe v5))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v4
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe ltInt (coe v4) (coe v1))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe du_has_920 (coe v0) (coe v4)))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v4 v5
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v4 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_880
                   (coe v4))
                (coe du_own_928 (coe v0) (coe v1) (coe v5))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Tree.addends
d_addends_968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_addends_968 ~v0 v1 = du_addends_968 v1
du_addends_968 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_addends_968 v0
  = let v1
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v2 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v4 v5
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536 (coe v2))
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe du_addends_968 (coe v4)) (coe du_addends_968 (coe v5)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.addOf
d_addOf_980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_addOf_980 ~v0 v1 = du_addOf_980 v1
du_addOf_980 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_addOf_980 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v2 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v4 v5
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536 (coe v2))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.isKid
d_isKid_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isKid_990 ~v0 v1 v2 = du_isKid_990 v1 v2
du_isKid_990 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isKid_990 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v3
           -> coe du_has_920 (coe v0) (coe v3)
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.isVar
d_isVar_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isVar_1000 ~v0 v1 v2 = du_isVar_1000 v1 v2
du_isVar_1000 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isVar_1000 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v3
           -> coe eqInt (coe v0) (coe v3)
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.isZero
d_isZero_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isZero_1010 ~v0 v1 = du_isZero_1010 v1
du_isZero_1010 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isZero_1010 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> case coe v3 of
                       0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ | coe geqInt (coe v3) (coe (0 :: Integer)) -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.sumOf
d_sumOf_1014 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_sumOf_1014 ~v0 v1 v2 v3 v4 = du_sumOf_1014 v1 v2 v3 v4
du_sumOf_1014 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
du_sumOf_1014 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe du_addOf_980 (coe v3))
      (coe
         (\ v4 ->
            coe
              du_at_1034 (coe v0) (coe v1) (coe v2) (coe v4)
              (coe du_addends_968 (coe v3))))
-- Once.LinCore.CoreOpt.Recognise.Tree._.single
d_single_1028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Bool
d_single_1028 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_single_1028 v5 v6
du_single_1028 ::
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Bool
du_single_1028 v0 v1
  = coe
      eqInt
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268
         (coe
            MAlonzo.Code.Data.List.Base.du_filter'7495'_674
            (coe du_isVar_1000 (coe v1)) v0))
      (coe (1 :: Integer))
-- Once.LinCore.CoreOpt.Recognise.Tree._.at
d_at_1034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_TreeFold_840
d_at_1034 ~v0 v1 v2 v3 ~v4 v5 v6 = du_at_1034 v1 v2 v3 v5 v6
du_at_1034 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_TreeFold_840
du_at_1034 v0 v1 v2 v3 v4
  = coe
      du_terms_1044 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v5 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe du_isKid_990 (coe v0) (coe v5)))
         v4)
-- Once.LinCore.CoreOpt.Recognise.Tree._._.terms
d_terms_1044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_TreeFold_840
d_terms_1044 ~v0 v1 v2 v3 ~v4 v5 v6 v7
  = du_terms_1044 v1 v2 v3 v5 v6 v7
du_terms_1044 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_TreeFold_840
du_terms_1044 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_isZero_1010 (coe v2))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Data.Bool.ListAction.du_all_18
               (coe du_single_1028 (coe v4)) (coe v0))
            (coe
               MAlonzo.Code.Data.Bool.ListAction.du_all_18
               (coe du_own_928 (coe v0) (coe v1)) (coe v5))))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            C_tsum_846
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 (coe v3)
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                     (coe (1 :: Integer)))
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                     (coe (0 :: Integer)))))
            (coe v5)))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.CoreOpt.Recognise.Tree.plusK
d_plusK_1052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plusK_1052 ~v0 v1 = du_plusK_1052 v1
du_plusK_1052 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plusK_1052 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v2 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v4 v5
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v6
                         -> case coe v5 of
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v7 v8
                                -> case coe v7 of
                                     MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                       -> case coe v8 of
                                            _ | coe geqInt (coe v8) (coe (0 :: Integer)) ->
                                                coe
                                                  MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536
                                                     (coe v2))
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                     (coe
                                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                        (coe v6)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                           (coe v2) (coe v8))))
                                                  (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v6 v7
                         -> case coe v6 of
                              MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                -> case coe v7 of
                                     _ | coe geqInt (coe v7) (coe (0 :: Integer)) ->
                                         case coe v5 of
                                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v8
                                             -> coe
                                                  MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536
                                                     (coe v2))
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                     (coe
                                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                        (coe v8)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                           (coe v2) (coe v7))))
                                                  (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                           _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.Up
d_Up_1068 a0 = ()
data T_Up_1068 = C_second_1070 | C_first_1072
-- Once.LinCore.CoreOpt.Recognise.Tree.upOf
d_upOf_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 -> Maybe T_Up_1068
d_upOf_1074 ~v0 v1 = du_upOf_1074 v1
du_upOf_1074 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 -> Maybe T_Up_1068
du_upOf_1074 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Arith.CmpOp.C_c'45'lt_8
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_second_1070)
         MAlonzo.Code.Once.Arith.CmpOp.C_c'45'le_10
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_second_1070)
         MAlonzo.Code.Once.Arith.CmpOp.C_c'45'gt_12
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_first_1072)
         MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ge_14
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_first_1072)
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.intCmp
d_intCmp_1080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe MAlonzo.Code.Once.Arith.SigOp.Compare.T_CmpAt_8 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
d_intCmp_1080 ~v0 ~v1 v2 = du_intCmp_1080 v2
du_intCmp_1080 ::
  Maybe MAlonzo.Code.Once.Arith.SigOp.Compare.T_CmpAt_8 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
du_intCmp_1080 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.Arith.SigOp.Compare.C_int'45'c_10 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.cmpOf
d_cmpOf_1084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
d_cmpOf_1084 ~v0 v1 = du_cmpOf_1084 v1
du_cmpOf_1084 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
du_cmpOf_1084 v0
  = coe
      du_intCmp_1080
      (coe
         MAlonzo.Code.Once.Arith.SigOp.Compare.du_cmp'45'of_18
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_sem_118
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))
-- Once.LinCore.CoreOpt.Recognise.Tree.constOf
d_constOf_1088 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe Integer
d_constOf_1088 ~v0 v1 = du_constOf_1088 v1
du_constOf_1088 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe Integer
du_constOf_1088 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.Height.hgt
d_hgt_1096 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  T_Up_1068 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_TreeFold_840
d_hgt_1096 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_hgt_1096 v1 v2 v3 v4 v5 v6 v7
du_hgt_1096 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  T_Up_1068 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_TreeFold_840
du_hgt_1096 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> case coe v8 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> case coe v6 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                      -> case coe v12 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
                             -> coe
                                  du_side_1128 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v9)
                                  (coe v10) (coe v11) (coe v14) (coe v4)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Tree.Height._.is
d_is_1122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  T_Up_1068 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_is_1122 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11 v12 v13
  = du_is_1122 v1 v7 v8 v12 v13
du_is_1122 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
du_is_1122 v0 v1 v2 v3 v4
  = if coe v3
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                C_thgt_854 (coe v0)
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 (coe v1)
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                         (coe (0 :: Integer)))
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790
                         (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) (coe v2))))
                (coe v4))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Tree.Height._.side
d_side_1128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  T_Up_1068 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer -> T_Up_1068 -> Maybe T_TreeFold_840
d_side_1128 ~v0 v1 v2 v3 v4 ~v5 v6 v7 v8 v9 ~v10 v11 v12
  = du_side_1128 v1 v2 v3 v4 v6 v7 v8 v9 v11 v12
du_side_1128 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer -> Integer -> Integer -> T_Up_1068 -> Maybe T_TreeFold_840
du_side_1128 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      C_second_1070
        -> coe
             du_is_1122 (coe v0) (coe v5) (coe v6)
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe eqInt (coe v4) (coe v2))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe eqInt (coe v7) (coe v3)) (coe eqInt (coe v6) (coe v8))))
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                      (coe (0 :: Integer)))
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                      (coe (1 :: Integer)))))
      C_first_1072
        -> coe
             du_is_1122 (coe v0) (coe v5) (coe v6)
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe eqInt (coe v4) (coe v3))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe eqInt (coe v7) (coe v2)) (coe eqInt (coe v6) (coe v8))))
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                      (coe (1 :: Integer)))
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                      (coe (0 :: Integer)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Tree.Height.two
d_two_1130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Bool
d_two_1130 ~v0 v1 v2 v3 = du_two_1130 v1 v2 v3
du_two_1130 :: [Integer] -> Integer -> Integer -> Bool
du_two_1130 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v0)
         (coe (2 :: Integer)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_has_920 (coe v0) (coe v1))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_has_920 (coe v0) (coe v2))
            (coe
               MAlonzo.Code.Data.Bool.Base.d_not_22
               (coe eqInt (coe v1) (coe v2)))))
-- Once.LinCore.CoreOpt.Recognise.Tree.Height.hgtOf
d_hgtOf_1138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_hgtOf_1138 ~v0 v1 v2 v3 = du_hgtOf_1138 v1 v2 v3
du_hgtOf_1138 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
du_hgtOf_1138 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_828 v4 v5 v6
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v7 v8
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v9 v10
                         -> case coe v9 of
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v11
                                -> case coe v10 of
                                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v12
                                       -> coe
                                            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                            (coe du_two_1130 (coe v0) (coe v11) (coe v12))
                                            (coe
                                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                               (coe du_constOf_1088 (coe v1))
                                               (coe
                                                  (\ v13 ->
                                                     coe
                                                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                       (coe du_cmpOf_1084 (coe v7))
                                                       (coe
                                                          (\ v14 ->
                                                             coe
                                                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                               (coe du_upOf_1074 (coe v14))
                                                               (coe
                                                                  (\ v15 ->
                                                                     coe
                                                                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                       (coe du_plusK_1052 (coe v5))
                                                                       (coe
                                                                          (\ v16 ->
                                                                             coe
                                                                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                               (coe
                                                                                  du_plusK_1052
                                                                                  (coe v6))
                                                                               (coe
                                                                                  du_hgt_1096
                                                                                  (coe v13) (coe v7)
                                                                                  (coe v11)
                                                                                  (coe v12)
                                                                                  (coe v15)
                                                                                  (coe
                                                                                     v16)))))))))))
                                            (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Tree.sameL
d_sameL_1170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_sameL_1170 ~v0 v1 v2 = du_sameL_1170 v1 v2
du_sameL_1170 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_sameL_1170 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v4
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                              _ -> coe v2
                       _ -> coe v2
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v4
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
                                -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                              _ -> coe v2
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v3 v4
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_sameL_1170 (coe v3) (coe v5))
                       (coe du_sameL_1170 (coe v4) (coe v6))
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.isTree
d_isTree_1184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isTree_1184 ~v0 v1 v2 = du_isTree_1184 v1 v2
du_isTree_1184 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isTree_1184 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v4 v5
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                         -> coe du_sameL_1170 (coe v0) (coe v5)
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.fieldsOf
d_fieldsOf_1194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fieldsOf_1194 ~v0 v1 v2 = du_fieldsOf_1194 v1 v2
du_fieldsOf_1194 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_fieldsOf_1194 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v3 v4
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe du_fieldsOf_1194 (coe v3) (coe v5))
                       (coe
                          (\ v7 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                               (coe du_fieldsOf_1194 (coe v4) (coe v6))
                               (coe
                                  (\ v8 ->
                                     coe
                                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                       (coe
                                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                          (coe v8))))))
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.isNil
d_isNil_1220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isNil_1220 ~v0 v1 = du_isNil_1220 v1
du_isNil_1220 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isNil_1220 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.Node.ks
d_ks_1232 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_ks_1232 v0 v1 ~v2 = du_ks_1232 v0 v1
du_ks_1232 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> [Integer]
du_ks_1232 v0 v1
  = coe d_kidsOf_890 (coe v0) (coe v1) (coe (0 :: Integer))
-- Once.LinCore.CoreOpt.Recognise.Tree.Node.placed
d_placed_1234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Bool
d_placed_1234 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_has_920 (coe du_ks_1232 (coe v0) (coe v1)) (coe v3))
                (coe du_isKid_990 (coe du_ks_1232 (coe v0) (coe v1)) (coe v5))
                (coe
                   du_own_928 (coe du_ks_1232 (coe v0) (coe v1)) (coe v2) (coe v5)))
             (coe
                d_placed_1234 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Tree.Node.kept
d_kept_1244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_kept_1244 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v6
           -> case coe v6 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v7
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe du_fieldsOf_1194 (coe v1) (coe v7))
                       (coe
                          (\ v8 ->
                             coe
                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                               (coe
                                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                  (coe
                                     d_placed_1234 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
                                     (coe v8))
                                  (coe
                                     MAlonzo.Code.Data.Bool.ListAction.du_all_18
                                     (coe
                                        (\ v9 ->
                                           eqInt
                                             (coe
                                                MAlonzo.Code.Data.List.Base.du_length_268
                                                (coe
                                                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                                                   (coe du_isVar_1000 (coe v9)) v8))
                                             (coe (1 :: Integer))))
                                     (coe du_ks_1232 (coe v0) (coe v1))))
                               (coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe C_tnode_860 (coe v3) (coe v8)))
                               (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))
                _ -> coe v5
         _ -> coe v5)
-- Once.LinCore.CoreOpt.Recognise.Tree.Node.node
d_node_1258 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_node_1258 v0 v1 v2 v3
  = let v4
          = d_kept_1244
              (coe v0) (coe v1) (coe v2)
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_828 v5 v6 v7
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   du_own_928 (coe du_ks_1232 (coe v0) (coe v1)) (coe v2) (coe v5))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe du_isNil_1220 (coe v7))
                   (coe
                      d_kept_1244 (coe v0) (coe v1) (coe v2)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
                      (coe v6))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe du_isNil_1220 (coe v6))
                      (coe
                         d_kept_1244 (coe v0) (coe v1) (coe v2)
                         (coe
                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
                         (coe v7))
                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> coe v4)
-- Once.LinCore.CoreOpt.Recognise.Tree.Node.nodeOf
d_nodeOf_1268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_nodeOf_1268 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_isNil_1220 (coe v3))
      (coe d_node_1258 (coe v0) (coe v1) (coe v2) (coe v4))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.CoreOpt.Recognise.Tree.isInt
d_isInt_1274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isInt_1274 ~v0 v1 = du_isInt_1274 v1
du_isInt_1274 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isInt_1274 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.treeFold?
d_treeFold'63'_1286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_TreeFold_840
d_treeFold'63'_1286 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe d_layerOf_914 (coe v0) (coe v6))
      (coe
         (\ v8 ->
            coe
              du_read_1302 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
              (coe v7) (coe v8)
              (coe d_layIn_862 (coe v0) (coe v8) (coe (0 :: Integer)))))
-- Once.LinCore.CoreOpt.Recognise.Tree._.read
d_read_1302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_TreeFold_840
d_read_1302 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 v9
  = du_read_1302 v0 v1 v2 v3 v4 v5 v7 v8 v9
du_read_1302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_TreeFold_840
du_read_1302 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_isInt_1274 (coe v4))
             (coe
                du_at_1320 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v9) (coe du_walk_1314 (coe v0) (coe v7) (coe v10)))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_isTree_1184 (coe v7) (coe v4))
                (coe
                   du_at_1320 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v9) (coe d_nodeOf_1268 (coe v0) (coe v7) (coe v10)))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Tree._._.walk
d_walk_1314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_walk_1314 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12
  = du_walk_1314 v0 v8 v10 v11 v12
du_walk_1314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
du_walk_1314 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         du_sumOf_1014
         (coe d_kidsOf_890 (coe v0) (coe v1) (coe (0 :: Integer))) (coe v2)
         (coe v3) (coe v4))
      (coe
         du_hgtOf_1138
         (coe d_kidsOf_890 (coe v0) (coe v1) (coe (0 :: Integer))) (coe v3)
         (coe v4))
-- Once.LinCore.CoreOpt.Recognise.Tree._._.at
d_at_1320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  (MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   Maybe T_TreeFold_840) ->
  Maybe T_TreeFold_840
d_at_1320 v0 v1 v2 v3 v4 v5 ~v6 v7 ~v8 v9 ~v10 v11
  = du_at_1320 v0 v1 v2 v3 v4 v5 v7 v9 v11
du_at_1320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   Maybe T_TreeFold_840) ->
  Maybe T_TreeFold_840
du_at_1320 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)))
      (coe
         (\ v9 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                    (coe v7)))
              (coe v8 v9)))
