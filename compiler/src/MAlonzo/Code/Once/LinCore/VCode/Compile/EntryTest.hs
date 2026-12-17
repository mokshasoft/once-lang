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

module MAlonzo.Code.Once.LinCore.VCode.Compile.EntryTest where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.EntryTest._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.EntryTest._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.EntryTest._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.EntryTest._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.EntryTest._.VBlock.body
d_body_242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.EntryTest._.VBlock.params
d_params_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.EntryTest._.VFun.blocks
d_blocks_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.EntryTest._.VFun.entry
d_entry_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.EntryTest._.VFun.frame
d_frame_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.EntryTest._.VFun.name
d_name_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.EntryTest._.VFun.params
d_params_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.EntryTest._.VFun.retw
d_retw_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.EntryTest.nth
d_nth_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> [AgdaAny] -> Integer -> Maybe AgdaAny
d_nth_336 ~v0 ~v1 v2 v3 = du_nth_336 v2 v3
du_nth_336 :: [AgdaAny] -> Integer -> Maybe AgdaAny
du_nth_336 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_nth_336 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.EntryTest.index
d_index_350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Maybe Integer
d_index_350 ~v0 v1 v2 = du_index_350 v1 v2
du_index_350 :: Integer -> [Integer] -> Maybe Integer
du_index_350 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe (0 :: Integer)))
             (coe
                MAlonzo.Code.Data.Maybe.Base.du_map_64
                (\ v4 -> addInt (coe (1 :: Integer)) (coe v4))
                (coe du_index_350 (coe v0) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.EntryTest.Const
d_Const_360 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Const_360 = erased
-- Once.LinCore.VCode.Compile.EntryTest.constants
d_constants_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_constants_362 ~v0 v1 v2 = du_constants_362 v1 v2
du_constants_362 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_constants_362 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v5 v6 v7
                  -> coe
                       du_constants_362
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                             (coe
                                (\ v8 ->
                                   coe
                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 (coe v5)
                                     (coe v8) (coe v7))))
                          (coe v0))
                       (coe v4)
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v5 v6
                  -> coe
                       du_constants_362
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                             (coe
                                (\ v7 ->
                                   coe
                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 (coe v7)
                                     (coe v6))))
                          (coe v0))
                       (coe v4)
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
           -> coe du_all_404 (coe v0) (coe v3)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.EntryTest._.look
d_look_392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  Maybe (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26)
d_look_392 ~v0 ~v1 ~v2 v3 v4 = du_look_392 v3 v4
du_look_392 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  Maybe (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26)
du_look_392 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v1) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_look_392 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.EntryTest._.all
d_all_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  [Integer] ->
  Maybe [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_all_404 ~v0 v1 ~v2 v3 = du_all_404 v1 v3
du_all_404 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  Maybe [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_all_404 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe du_look_392 (coe v0) (coe v2))
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_map_64
                     (coe MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4))
                     (coe du_all_404 (coe v0) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.EntryTest.test
d_test_418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_test_418 ~v0 v1 = du_test_418 v1
du_test_418 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_test_418 v0
  = coe
      du_at_426 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))
-- Once.LinCore.VCode.Compile.EntryTest._.at
d_at_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_426 ~v0 v1 v2 = du_at_426 v1 v2
du_at_426 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_426 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
           -> case coe v5 of
                []
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe
                          du_index_350 (coe v3)
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
                       (coe
                          (\ v8 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                               (coe
                                  du_nth_336
                                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
                                  (coe v4))
                               (coe
                                  (\ v9 ->
                                     coe
                                       MAlonzo.Code.Data.Maybe.Base.du_map_64
                                       (\ v10 ->
                                          coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                                            (coe v10))
                                       (coe
                                          du_constants_362 (coe v5)
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222
                                             (coe v9)))))))
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.EntryTest.Calls.Out
d_Out_452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] -> ()
d_Out_452 = erased
-- Once.LinCore.VCode.Compile.EntryTest.Calls.code
d_code_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_code_454 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
              (coe
                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v5)) in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v8 v9
           -> let v10
                    = coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v8)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                              (coe
                                 d_code_454 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v9))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                           (coe
                              d_code_454 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                              (coe v9))) in
              coe
                (case coe v8 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v11 v12 v13
                     -> coe
                          d_callK_456 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                          (coe v11) (coe v12) (coe v13) (coe v9)
                          (coe
                             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                             (coe
                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v1 v11)
                                (coe
                                   eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v13)
                                   (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)))
                             (coe du_nth_336 (coe v12) (coe v2))
                             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                   _ -> coe v10)
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.EntryTest.Calls.callK
d_callK_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_callK_456 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v11)
                (coe addInt (coe (1 :: Integer)) (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v6)
                            (coe v7) (coe du_ds_516 (coe v5) (coe v8)))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                            (coe addInt (coe (2 :: Integer)) (coe v4))
                            (coe du_ds_516 (coe v5) (coe v8)))))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                         (coe
                            MAlonzo.Code.Data.List.Base.du_foldr_216
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192)
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                               (coe addInt (coe (2 :: Integer)) (coe v4))
                               (coe du_es_518 (coe v5) (coe v8)))
                            (coe
                               MAlonzo.Code.Data.List.Base.du_zipWith_104 (coe (\ v12 -> v12))
                               (coe v3) (coe du_es_518 (coe v5) (coe v8)))))
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v8)
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                               (coe
                                  du_rest_524 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                  (coe v8) (coe v9))))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe
                                  du_rest_524 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                  (coe v8) (coe v9)))))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_rest_524 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                         (coe v8) (coe v9)))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v6)
                   (coe v7) (coe v8))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      d_code_454 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe v9))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe
                   d_code_454 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v9)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.EntryTest.Calls._.w
d_w_514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> Integer
d_w_514 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 = du_w_514 v8
du_w_514 :: [Integer] -> Integer
du_w_514 v0 = coe MAlonzo.Code.Data.List.Base.du_length_268 v0
-- Once.LinCore.VCode.Compile.EntryTest.Calls._.ds
d_ds_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> [Integer]
d_ds_516 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_ds_516 v5 v8
du_ds_516 :: Integer -> [Integer] -> [Integer]
du_ds_516 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22 (coe addInt (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.d_upTo_402 (coe du_w_514 (coe v1)))
-- Once.LinCore.VCode.Compile.EntryTest.Calls._.es
d_es_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> [Integer]
d_es_518 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_es_518 v5 v8
du_es_518 :: Integer -> [Integer] -> [Integer]
du_es_518 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe addInt (coe addInt (coe du_w_514 (coe v1)) (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.d_upTo_402 (coe du_w_514 (coe v1)))
-- Once.LinCore.VCode.Compile.EntryTest.Calls._.rest
d_rest_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rest_524 v0 v1 v2 v3 v4 v5 ~v6 ~v7 v8 v9 ~v10
  = du_rest_524 v0 v1 v2 v3 v4 v5 v8 v9
du_rest_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_rest_524 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      d_code_454 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe addInt (coe (3 :: Integer)) (coe v4))
      (coe
         addInt (coe addInt (coe du_w_514 (coe v6)) (coe du_w_514 (coe v6)))
         (coe v5))
      (coe v7)
-- Once.LinCore.VCode.Compile.EntryTest.Calls.blocks
d_blocks_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blocks_534 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v6)
      (:) v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_o_552 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                         (coe v7))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      d_r_554 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe v7) (coe v8))))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_o_552 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                         (coe v7))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      d_r_554 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe v7) (coe v8))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.EntryTest.Calls._.o
d_o_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_o_552 v0 v1 v2 v3 v4 v5 v6 ~v7 = du_o_552 v0 v1 v2 v3 v4 v5 v6
du_o_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_o_552 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_code_454 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6))
-- Once.LinCore.VCode.Compile.EntryTest.Calls._.r
d_r_554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool) ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r_554 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      d_blocks_534 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         addInt
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                  (coe
                     du_o_552 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                     (coe v6)))))
         (coe v4))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               du_o_552 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6))))
      (coe v7)
-- Once.LinCore.VCode.Compile.EntryTest.testF
d_testF_556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_testF_556 v0 v1
  = coe d_at_564 (coe v0) (coe v1) (coe du_test_418 (coe v1))
-- Once.LinCore.VCode.Compile.EntryTest._.at
d_at_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_at_564 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v1))
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v1))
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe d_r_574 (coe v0) (coe v1) (coe v4) (coe v5)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe d_r_574 (coe v0) (coe v1) (coe v4) (coe v5))))
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.EntryTest._._.r
d_r_574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r_574 v0 v1 v2 v3
  = coe
      d_blocks_534 (coe v0)
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_236
              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))
              (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v4))))
      (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268
         (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_2096
            (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))
