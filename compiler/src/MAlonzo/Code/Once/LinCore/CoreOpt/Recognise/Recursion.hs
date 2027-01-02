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
import qualified MAlonzo.Code.Agda.Builtin.Equality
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
-- Once.LinCore.CoreOpt.Recognise.Recursion.Answer
d_Answer_858 a0 = ()
data T_Answer_858 = C_rets_860 | C_pick_862
-- Once.LinCore.CoreOpt.Recognise.Recursion.Recursion
d_Recursion_864 a0 = ()
data T_Recursion_864
  = C_recursion_882 Integer
                    [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
                    [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] T_Answer_858
-- Once.LinCore.CoreOpt.Recognise.Recursion.Recursion.width
d_width_874 :: T_Recursion_864 -> Integer
d_width_874 v0
  = case coe v0 of
      C_recursion_882 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.Recursion.nils
d_nils_876 ::
  T_Recursion_864 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_nils_876 v0
  = case coe v0 of
      C_recursion_882 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.Recursion.nodes
d_nodes_878 ::
  T_Recursion_864 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_nodes_878 v0
  = case coe v0 of
      C_recursion_882 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.Recursion.given
d_given_880 :: T_Recursion_864 -> T_Answer_858
d_given_880 v0
  = case coe v0 of
      C_recursion_882 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.widthOf
d_widthOf_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Maybe Integer
d_widthOf_884 ~v0 v1 = du_widthOf_884 v1
du_widthOf_884 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Maybe Integer
du_widthOf_884 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe du_widthOf_884 (coe v2))
                (coe
                   (\ v4 ->
                      coe
                        MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                        (coe du_widthOf_884 (coe v3))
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
d_answer_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_answer_898 v0 v1 v2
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
                du_both_910 (coe v0) (coe v5)
                (coe d_answer_898 (coe v0) (coe v4) (coe v2))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Recursion._.both
d_both_910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_910 v0 ~v1 v2 ~v3 v4 = du_both_910 v0 v2 v4
du_both_910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_910 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe d_answer_898 (coe v0) (coe v1) (coe v4))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe d_answer_898 (coe v0) (coe v1) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.wordsOf
d_wordsOf_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_wordsOf_920 ~v0 v1 v2 = du_wordsOf_920 v1 v2
du_wordsOf_920 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_wordsOf_920 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v3 v4
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe du_wordsOf_920 (coe v3) (coe v5))
                       (coe
                          (\ v7 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                               (coe du_wordsOf_920 (coe v4) (coe v6))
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
d_layer_946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layer_946 v0 v1 v2 v3 v4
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
                   (coe d_answer_898 (coe v0) (coe v1) (coe v4)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe addInt (coe (1 :: Integer)) (coe v3))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe d_answer_898 (coe v0) (coe v1) (coe v4))))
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
                du_both_970 (coe v0) (coe v1) (coe v7)
                (coe d_layer_946 (coe v0) (coe v1) (coe v6) (coe v3) (coe v4))
         _ -> coe v5)
-- Once.LinCore.CoreOpt.Recognise.Recursion.Layer._.both
d_both_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_970 v0 v1 ~v2 v3 ~v4 ~v5 v6 = du_both_970 v0 v1 v3 v6
du_both_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_970 v0 v1 v2 v3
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
                          (coe d_layer_946 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe d_layer_946 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Recursion.straight
d_straight_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_straight_984 ~v0 v1 v2 = du_straight_984 v1 v2
du_straight_984 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_straight_984 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v3 v4
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_straight_984 (coe v0) (coe v3))
                (coe du_straight_984 (coe v0) (coe v4))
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
                (coe du_straight_984 (coe v0) (coe v4))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Recursion.pickParts
d_pickParts_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pickParts_1010 ~v0 v1 v2 v3 = du_pickParts_1010 v1 v2 v3
du_pickParts_1010 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pickParts_1010 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         1 -> case coe v2 of
                (:) v4 v5
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_828 v6 v7 v8
                         -> case coe v5 of
                              []
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe du_straight_984 (coe v0) (coe v6))
                                        (coe
                                           MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                           (coe du_straight_984 (coe v0) (coe v7))
                                           (coe du_straight_984 (coe v0) (coe v8))))
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                                              (coe v6))))
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         _ | coe geqInt (coe v1) (coe (1 :: Integer)) -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Recursion.picked
d_picked_1026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_Recursion_864
d_picked_1026 ~v0 v1 v2 v3 v4 = du_picked_1026 v1 v2 v3 v4
du_picked_1026 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_Recursion_864
du_picked_1026 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_map_64
      (\ v4 ->
         coe
           C_recursion_882 (coe (1 :: Integer)) (coe v2)
           (coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe
                    MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4)))
                 (coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
           (coe C_pick_862))
      (coe du_pickParts_1010 (coe v0) (coe v1) (coe v3))
-- Once.LinCore.CoreOpt.Recognise.Recursion.pick-cs
d_pick'45'cs_1050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pick'45'cs_1050 = erased
-- Once.LinCore.CoreOpt.Recognise.Recursion._.ifC
d_ifC_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ifC_1074 = erased
-- Once.LinCore.CoreOpt.Recognise.Recursion.picked-pick
d_picked'45'pick_1128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  T_Recursion_864 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_picked'45'pick_1128 = erased
-- Once.LinCore.CoreOpt.Recognise.Recursion._.at
d_at_1150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  T_Recursion_864 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_1150 = erased
-- Once.LinCore.CoreOpt.Recognise.Recursion.recursion?
d_recursion'63'_1160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Recursion_864
d_recursion'63'_1160 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_906
         (coe v0) (coe v6))
      (coe
         (\ v8 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe du_widthOf_884 (coe v4))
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
                                          d_layer_946 (coe v0) (coe v4) (coe v8)
                                          (coe (0 :: Integer))
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                             (coe
                                                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                                (coe v0) (coe v8) (coe (0 :: Integer))))))))
                              (coe
                                 (\ v11 ->
                                    coe
                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                      (coe du_wordsOf_920 (coe v4) (coe v10))
                                      (coe
                                         (\ v12 ->
                                            coe
                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                              (coe du_wordsOf_920 (coe v4) (coe v11))
                                              (coe
                                                 du_read_1176 (coe v0) (coe v8) (coe v9)
                                                 (coe v12))))))))))))
-- Once.LinCore.CoreOpt.Recognise.Recursion._.read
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
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_Recursion_864
d_read_1176 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11
  = du_read_1176 v0 v8 v9 v10 v11
du_read_1176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_Recursion_864
du_read_1176 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_all_18
            (coe du_straight_984 (coe (0 :: Integer))) (coe v3))
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_all_18
            (coe
               du_straight_984
               (coe
                  addInt
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                        (coe v0) (coe v1) (coe (0 :: Integer))))
                  (coe
                     mulInt
                     (coe
                        MAlonzo.Code.Data.List.Base.du_length_268
                        (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                           (coe v0) (coe v1) (coe (0 :: Integer))))
                     (coe v2))))
            (coe v4)))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe C_recursion_882 (coe v2) (coe v3) (coe v4) (coe C_rets_860)))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_all_18
            (coe du_straight_984 (coe (0 :: Integer))) (coe v3))
         (coe
            du_picked_1026
            (coe
               addInt
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                     (coe v0) (coe v1) (coe (0 :: Integer))))
               (coe
                  mulInt
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                        (coe v0) (coe v1) (coe (0 :: Integer))))
                  (coe v2)))
            (coe v2) (coe v3) (coe v4))
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
