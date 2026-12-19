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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion where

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
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.Recognise.Recursion._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.CoreOpt.Recognise.Recursion._.LF
d_LF_72 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Recursion._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Recursion._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Recognise.Recursion._.SV
d_SV_778 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Recursion.Recursion
d_Recursion_842 a0 = ()
data T_Recursion_842
  = C_recursion_856 Integer
                    [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
                    [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
-- Once.LinCore.CoreOpt.Recognise.Recursion.Recursion.width
d_width_850 :: T_Recursion_842 -> Integer
d_width_850 v0
  = case coe v0 of
      C_recursion_856 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.Recursion.nils
d_nils_852 ::
  T_Recursion_842 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_nils_852 v0
  = case coe v0 of
      C_recursion_856 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.Recursion.nodes
d_nodes_854 ::
  T_Recursion_842 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_nodes_854 v0
  = case coe v0 of
      C_recursion_856 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.widthOf
d_widthOf_858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Maybe Integer
d_widthOf_858 ~v0 v1 = du_widthOf_858 v1
du_widthOf_858 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Maybe Integer
du_widthOf_858 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe du_widthOf_858 (coe v2))
                (coe
                   (\ v4 ->
                      coe
                        MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                        (coe du_widthOf_858 (coe v3))
                        (coe
                           (\ v5 ->
                              coe
                                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                (coe addInt (coe v4) (coe v5))))))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe (1 :: Integer))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Recursion.answer
d_answer_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_answer_872 v0 v1 v2
  = let v3
          = coe
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                 (coe v2))
              (coe addInt (coe (1 :: Integer)) (coe v2)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v4 v5
           -> coe
                du_both_884 (coe v0) (coe v5)
                (coe d_answer_872 (coe v0) (coe v4) (coe v2))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Recursion._.both
d_both_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_884 v0 ~v1 v2 ~v3 v4 = du_both_884 v0 v2 v4
du_both_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_884 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe d_answer_872 (coe v0) (coe v1) (coe v4))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe d_answer_872 (coe v0) (coe v1) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.wordsOf
d_wordsOf_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_wordsOf_894 ~v0 v1 v2 = du_wordsOf_894 v1 v2
du_wordsOf_894 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_wordsOf_894 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v3 v4
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe du_wordsOf_894 (coe v3) (coe v5))
                       (coe
                          (\ v7 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                               (coe du_wordsOf_894 (coe v4) (coe v6))
                               (coe
                                  (\ v8 ->
                                     coe
                                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                       (coe
                                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                          (coe v8))))))
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Recursion.Layer.layer
d_layer_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layer_920 v0 v1 v2 v3 v4
  = let v5
          = coe
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
              (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)
              (coe
                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
           -> coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe d_answer_872 (coe v0) (coe v1) (coe v4)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe addInt (coe (1 :: Integer)) (coe v3))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe d_answer_872 (coe v0) (coe v1) (coe v4))))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v6
           -> coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                   (coe v3))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v4))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v6 v7
           -> coe
                du_both_944 (coe v0) (coe v1) (coe v7)
                (coe d_layer_920 (coe v0) (coe v1) (coe v6) (coe v3) (coe v4))
         _ -> coe v5)
-- Once.LinCore.CoreOpt.Recognise.Recursion.Layer._.both
d_both_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_944 v0 v1 ~v2 v3 ~v4 ~v5 v6 = du_both_944 v0 v1 v3 v6
du_both_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_944 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                       (coe v4)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe d_layer_920 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe d_layer_920 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.straight
d_straight_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_straight_958 ~v0 v1 v2 = du_straight_958 v1 v2
du_straight_958 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_straight_958 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v3 v4
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_straight_958 (coe v0) (coe v3))
                (coe du_straight_958 (coe v0) (coe v4))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v3
           -> coe ltInt (coe v3) (coe v0)
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v3 v4
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_880
                   (coe v3))
                (coe du_straight_958 (coe v0) (coe v4))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Recursion.recursion?
d_recursion'63'_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Recursion_842
d_recursion'63'_992 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_914
         (coe v0) (coe v6))
      (coe
         (\ v8 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe du_widthOf_858 (coe v4))
              (coe
                 (\ v9 ->
                    coe
                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                         (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v7)
                         (coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
                         (coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)))
                      (coe
                         (\ v10 ->
                            coe
                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                              (coe
                                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                                 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v7)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                    (coe v2))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                       (coe
                                          d_layer_920 (coe v0) (coe v4) (coe v8)
                                          (coe (0 :: Integer))
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                             (coe
                                                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
                                                (coe v0) (coe v8) (coe (0 :: Integer))))))))
                              (coe
                                 (\ v11 ->
                                    coe
                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                      (coe du_wordsOf_894 (coe v4) (coe v10))
                                      (coe
                                         (\ v12 ->
                                            coe
                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                              (coe du_wordsOf_894 (coe v4) (coe v11))
                                              (coe
                                                 du_read_1008 (coe v0) (coe v8) (coe v9)
                                                 (coe v12))))))))))))
-- Once.LinCore.CoreOpt.Recognise.Recursion._.read
d_read_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_Recursion_842
d_read_1008 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11
  = du_read_1008 v0 v8 v9 v10 v11
du_read_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_Recursion_842
du_read_1008 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_all_18
            (coe du_straight_958 (coe (0 :: Integer))) (coe v3))
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_all_18
            (coe
               du_straight_958
               (coe
                  addInt
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
                        (coe v0) (coe v1) (coe (0 :: Integer))))
                  (coe
                     mulInt
                     (coe
                        MAlonzo.Code.Data.List.Base.du_length_268
                        (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_890
                           (coe v0) (coe v1) (coe (0 :: Integer))))
                     (coe v2))))
            (coe v4)))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe C_recursion_856 (coe v2) (coe v3) (coe v4)))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
