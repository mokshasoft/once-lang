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
  = C_tsum_846 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
               [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] |
    C_tnode_852 (Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
                [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
-- Once.LinCore.CoreOpt.Recognise.Tree.layIn
d_layIn_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layIn_854 v0 v1 v2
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
                du_both_872 (coe v0) (coe v5)
                (coe d_layIn_854 (coe v0) (coe v4) (coe v2))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Tree._.both
d_both_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_872 v0 ~v1 v2 ~v3 v4 = du_both_872 v0 v2 v4
du_both_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_872 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe d_layIn_854 (coe v0) (coe v1) (coe v4))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe d_layIn_854 (coe v0) (coe v1) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Tree.kidsOf
d_kidsOf_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_882 v0 v1 v2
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
                (coe d_kidsOf_882 (coe v0) (coe v4) (coe v2))
                (coe
                   d_kidsOf_882 (coe v0) (coe v5)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe d_layIn_854 (coe v0) (coe v4) (coe v2))))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Tree.flatL
d_flatL_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_flatL_896 ~v0 v1 = du_flatL_896 v1
du_flatL_896 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_flatL_896 v0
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
                (coe du_flatL_896 (coe v2)) (coe du_flatL_896 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.layerOf
d_layerOf_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_layerOf_906 v0 v1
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
                          (coe du_flatL_896 (coe v4))
                          (coe
                             ltInt (coe (1 :: Integer))
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268
                                (d_kidsOf_882 (coe v0) (coe v4) (coe (0 :: Integer))))))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.has
d_has_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Bool
d_has_912 ~v0 v1 v2 = du_has_912 v1 v2
du_has_912 :: [Integer] -> Integer -> Bool
du_has_912 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe eqInt (coe v1))
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Tree.own
d_own_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_own_920 ~v0 v1 v2 v3 = du_own_920 v1 v2 v3
du_own_920 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_own_920 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v4 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_own_920 (coe v0) (coe v1) (coe v4))
                (coe du_own_920 (coe v0) (coe v1) (coe v5))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v4
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe ltInt (coe v4) (coe v1))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe du_has_912 (coe v0) (coe v4)))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v4 v5
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v4 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_880
                   (coe v4))
                (coe du_own_920 (coe v0) (coe v1) (coe v5))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Tree.addends
d_addends_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_addends_960 ~v0 v1 = du_addends_960 v1
du_addends_960 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_addends_960 v0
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
                          (coe du_addends_960 (coe v4)) (coe du_addends_960 (coe v5)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Tree.addOf
d_addOf_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_addOf_972 ~v0 v1 = du_addOf_972 v1
du_addOf_972 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_addOf_972 v0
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
d_isKid_982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isKid_982 ~v0 v1 v2 = du_isKid_982 v1 v2
du_isKid_982 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isKid_982 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v3
           -> coe du_has_912 (coe v0) (coe v3)
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.isVar
d_isVar_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isVar_992 ~v0 v1 v2 = du_isVar_992 v1 v2
du_isVar_992 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isVar_992 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v3
           -> coe eqInt (coe v0) (coe v3)
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.isZero
d_isZero_1002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isZero_1002 ~v0 v1 = du_isZero_1002 v1
du_isZero_1002 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isZero_1002 v0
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
d_sumOf_1006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_sumOf_1006 ~v0 v1 v2 v3 v4 = du_sumOf_1006 v1 v2 v3 v4
du_sumOf_1006 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
du_sumOf_1006 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe du_addOf_972 (coe v3))
      (coe
         (\ v4 ->
            coe
              du_at_1026 (coe v0) (coe v1) (coe v2) (coe v4)
              (coe du_addends_960 (coe v3))))
-- Once.LinCore.CoreOpt.Recognise.Tree._.single
d_single_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Bool
d_single_1020 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_single_1020 v5 v6
du_single_1020 ::
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Bool
du_single_1020 v0 v1
  = coe
      eqInt
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268
         (coe
            MAlonzo.Code.Data.List.Base.du_filter'7495'_674
            (coe du_isVar_992 (coe v1)) v0))
      (coe (1 :: Integer))
-- Once.LinCore.CoreOpt.Recognise.Tree._.at
d_at_1026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_TreeFold_840
d_at_1026 ~v0 v1 v2 v3 ~v4 v5 v6 = du_at_1026 v1 v2 v3 v5 v6
du_at_1026 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_TreeFold_840
du_at_1026 v0 v1 v2 v3 v4
  = coe
      du_terms_1036 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v5 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe du_isKid_982 (coe v0) (coe v5)))
         v4)
-- Once.LinCore.CoreOpt.Recognise.Tree._._.terms
d_terms_1036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_TreeFold_840
d_terms_1036 ~v0 v1 v2 v3 ~v4 v5 v6 v7
  = du_terms_1036 v1 v2 v3 v5 v6 v7
du_terms_1036 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_TreeFold_840
du_terms_1036 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_isZero_1002 (coe v2))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Data.Bool.ListAction.du_all_18
               (coe du_single_1020 (coe v4)) (coe v0))
            (coe
               MAlonzo.Code.Data.Bool.ListAction.du_all_18
               (coe du_own_920 (coe v0) (coe v1)) (coe v5))))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe C_tsum_846 (coe v3) (coe v5)))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.CoreOpt.Recognise.Tree.sameL
d_sameL_1044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_sameL_1044 ~v0 v1 v2 = du_sameL_1044 v1 v2
du_sameL_1044 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_sameL_1044 v0 v1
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
                       (coe du_sameL_1044 (coe v3) (coe v5))
                       (coe du_sameL_1044 (coe v4) (coe v6))
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.isTree
d_isTree_1058 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isTree_1058 ~v0 v1 v2 = du_isTree_1058 v1 v2
du_isTree_1058 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isTree_1058 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v4 v5
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                         -> coe du_sameL_1044 (coe v0) (coe v5)
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Tree.fieldsOf
d_fieldsOf_1068 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fieldsOf_1068 ~v0 v1 v2 = du_fieldsOf_1068 v1 v2
du_fieldsOf_1068 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_fieldsOf_1068 v0 v1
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
                       (coe du_fieldsOf_1068 (coe v3) (coe v5))
                       (coe
                          (\ v7 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                               (coe du_fieldsOf_1068 (coe v4) (coe v6))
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
d_isNil_1094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isNil_1094 ~v0 v1 = du_isNil_1094 v1
du_isNil_1094 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isNil_1094 v0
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
d_ks_1106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_ks_1106 v0 v1 ~v2 = du_ks_1106 v0 v1
du_ks_1106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> [Integer]
du_ks_1106 v0 v1
  = coe d_kidsOf_882 (coe v0) (coe v1) (coe (0 :: Integer))
-- Once.LinCore.CoreOpt.Recognise.Tree.Node.placed
d_placed_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Bool
d_placed_1108 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_has_912 (coe du_ks_1106 (coe v0) (coe v1)) (coe v3))
                (coe du_isKid_982 (coe du_ks_1106 (coe v0) (coe v1)) (coe v5))
                (coe
                   du_own_920 (coe du_ks_1106 (coe v0) (coe v1)) (coe v2) (coe v5)))
             (coe
                d_placed_1108 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Tree.Node.kept
d_kept_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_kept_1118 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v6
           -> case coe v6 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v7
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe du_fieldsOf_1068 (coe v1) (coe v7))
                       (coe
                          (\ v8 ->
                             coe
                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                               (coe
                                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                  (coe
                                     d_placed_1108 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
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
                                                   (coe du_isVar_992 (coe v9)) v8))
                                             (coe (1 :: Integer))))
                                     (coe du_ks_1106 (coe v0) (coe v1))))
                               (coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe C_tnode_852 (coe v3) (coe v8)))
                               (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))
                _ -> coe v5
         _ -> coe v5)
-- Once.LinCore.CoreOpt.Recognise.Tree.Node.node
d_node_1132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_node_1132 v0 v1 v2 v3
  = let v4
          = d_kept_1118
              (coe v0) (coe v1) (coe v2)
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_828 v5 v6 v7
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   du_own_920 (coe du_ks_1106 (coe v0) (coe v1)) (coe v2) (coe v5))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe du_isNil_1094 (coe v7))
                   (coe
                      d_kept_1118 (coe v0) (coe v1) (coe v2)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
                      (coe v6))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe du_isNil_1094 (coe v6))
                      (coe
                         d_kept_1118 (coe v0) (coe v1) (coe v2)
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
d_nodeOf_1142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
d_nodeOf_1142 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_isNil_1094 (coe v3))
      (coe d_node_1132 (coe v0) (coe v1) (coe v2) (coe v4))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.CoreOpt.Recognise.Tree.isInt
d_isInt_1148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isInt_1148 ~v0 v1 = du_isInt_1148 v1
du_isInt_1148 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isInt_1148 v0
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
d_treeFold'63'_1160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_TreeFold_840
d_treeFold'63'_1160 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe d_layerOf_906 (coe v0) (coe v6))
      (coe
         (\ v8 ->
            coe
              du_read_1176 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
              (coe v7) (coe v8)
              (coe d_layIn_854 (coe v0) (coe v8) (coe (0 :: Integer)))))
-- Once.LinCore.CoreOpt.Recognise.Tree._.read
d_read_1176 ::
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
d_read_1176 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 v9
  = du_read_1176 v0 v1 v2 v3 v4 v5 v7 v8 v9
du_read_1176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_TreeFold_840
du_read_1176 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_isInt_1148 (coe v4))
             (coe
                du_at_1194 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v9) (coe du_walk_1188 (coe v0) (coe v7) (coe v10)))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_isTree_1058 (coe v7) (coe v4))
                (coe
                   du_at_1194 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v9) (coe d_nodeOf_1142 (coe v0) (coe v7) (coe v10)))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Tree._._.walk
d_walk_1188 ::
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
d_walk_1188 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12
  = du_walk_1188 v0 v8 v10 v11 v12
du_walk_1188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_TreeFold_840
du_walk_1188 v0 v1 v2 v3 v4
  = coe
      du_sumOf_1006
      (coe d_kidsOf_882 (coe v0) (coe v1) (coe (0 :: Integer))) (coe v2)
      (coe v3) (coe v4)
-- Once.LinCore.CoreOpt.Recognise.Tree._._.at
d_at_1194 ::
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
d_at_1194 v0 v1 v2 v3 v4 v5 ~v6 v7 ~v8 v9 ~v10 v11
  = du_at_1194 v0 v1 v2 v3 v4 v5 v7 v9 v11
du_at_1194 ::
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
du_at_1194 v0 v1 v2 v3 v4 v5 v6 v7 v8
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
