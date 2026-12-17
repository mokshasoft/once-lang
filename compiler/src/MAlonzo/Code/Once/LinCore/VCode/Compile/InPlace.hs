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

module MAlonzo.Code.Once.LinCore.VCode.Compile.InPlace where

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
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.InPlace._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.InPlace._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.InPlace._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.InPlace._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.InPlace._.VBlock.body
d_body_242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.InPlace._.VBlock.params
d_params_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.InPlace._.VFun.blocks
d_blocks_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.InPlace._.VFun.entry
d_entry_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.InPlace._.VFun.frame
d_frame_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.InPlace._.VFun.name
d_name_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.InPlace._.VFun.params
d_params_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.InPlace._.VFun.retw
d_retw_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.InPlace.link
d_link_340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
d_link_340 ~v0 = du_link_340
du_link_340 :: Integer
du_link_340 = coe (0 :: Integer)
-- Once.LinCore.VCode.Compile.InPlace.meets
d_meets_342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_meets_342 ~v0 v1 v2 = du_meets_342 v1 v2
du_meets_342 :: [Integer] -> [Integer] -> Bool
du_meets_342 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v1)
             (coe du_meets_342 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.InPlace.upK
d_upK_352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_upK_352 ~v0 v1 v2 = du_upK_352 v1 v2
du_upK_352 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_upK_352 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_upK_352 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
             (coe addInt (coe v0) (coe v2)) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v2)
             (coe addInt (coe v0) (coe v3)) (coe v4)
             (coe addInt (coe v0) (coe v5)) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.InPlace.InCell.root
d_root_394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_root_394 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_root_394 v5
du_root_394 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
du_root_394 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_root_394 (coe v3) in
              coe
                (case coe v2 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
                     -> coe
                          MAlonzo.Code.Data.Maybe.Base.du_map_64
                          (\ v7 ->
                             coe
                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                               (coe eqInt (coe v7) (coe v5)) (coe v6) (coe v7))
                          (coe du_root_394 (coe v3))
                   _ -> coe v4)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
           -> case coe v2 of
                (:) v3 v4
                  -> case coe v4 of
                       [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.InPlace.InCell.isRoot
d_isRoot_412 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer -> Integer -> Integer -> Maybe Integer -> Integer -> Bool
d_isRoot_412 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_isRoot_412 v5 v6
du_isRoot_412 :: Maybe Integer -> Integer -> Bool
du_isRoot_412 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe eqInt (coe v2) (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.InPlace.InCell.stays
d_stays_420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer -> Integer -> Integer -> Integer -> Integer -> Bool
d_stays_420 ~v0 ~v1 v2 ~v3 v4 v5 v6 = du_stays_420 v2 v4 v5 v6
du_stays_420 :: Integer -> Integer -> Integer -> Integer -> Bool
du_stays_420 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe eqInt (coe v3) (coe addInt (coe v1) (coe v4)))
                (coe ltInt (coe v2) (coe v0)))
-- Once.LinCore.VCode.Compile.InPlace.InCell.go
d_go_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [Integer] ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_go_428 ~v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10
  = du_go_428 v1 v2 v4 v5 v6 v7 v8 v9 v10
du_go_428 ::
  Integer ->
  Integer ->
  Integer ->
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [Integer] ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_go_428 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = let v9 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v8 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v10 v11
           -> let v12
                    = coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe
                           du_meets_342
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_350
                                 (coe v10))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352
                                 (coe v10)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v5) (coe v6)))
                        (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                        (coe
                           MAlonzo.Code.Data.Maybe.Base.du_map_64
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v10))
                           (coe
                              du_go_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                              (coe v6) (coe v7) (coe v11))) in
              coe
                (case coe v10 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v13 v14
                     -> coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v13
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v5) (coe v6)))
                          (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                          (coe
                             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v14 v5)
                             (coe
                                du_go_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v13) (coe v5))
                                (coe v6) (coe v7) (coe v11))
                             (coe
                                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v14 v6)
                                (coe
                                   du_go_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v13)
                                      (coe v6))
                                   (coe v7) (coe v11))
                                (coe
                                   MAlonzo.Code.Data.Maybe.Base.du_map_64
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                      (coe v10))
                                   (coe
                                      du_go_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v11)))))
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v13 v14 v15
                     -> coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v15 v6)
                          (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                          (coe
                             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v13 v6)
                             (coe
                                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                (coe eqInt (coe v14) (coe du_link_340))
                                (coe
                                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v15
                                      v5)
                                   (coe
                                      du_go_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6)
                                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v11))
                                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                                (coe
                                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v15
                                      v5)
                                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                   (coe
                                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                      (coe du_stays_420 (coe v1) (coe v2) (coe v14) (coe v15))
                                      (coe
                                         du_go_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v11))
                                      (coe
                                         MAlonzo.Code.Data.Maybe.Base.du_map_64
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                                               (coe v0) (coe v14) (coe v15)))
                                         (coe
                                            du_go_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                            (coe v5) (coe v6) (coe v7) (coe v11))))))
                             (coe
                                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                (coe
                                   du_meets_342
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v13)
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v15)
                                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                   (coe v5))
                                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                (coe
                                   MAlonzo.Code.Data.Maybe.Base.du_map_64
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                      (coe v10))
                                   (coe
                                      du_go_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v11)))))
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v13 v14
                     -> coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe du_isRoot_412 (coe v3) (coe v13))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                             (coe eqInt (coe v14) (coe v1))
                             (coe
                                du_go_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v13)
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                (coe v7) (coe v11))
                             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v13
                                (coe
                                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v5) (coe v6)))
                             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                             (coe
                                MAlonzo.Code.Data.Maybe.Base.du_map_64
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v10))
                                (coe
                                   du_go_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                   (coe v6) (coe v7) (coe v11))))
                   _ -> coe v12)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v10 v11
           -> case coe v5 of
                (:) v12 v13
                  -> case coe v13 of
                       []
                         -> case coe v6 of
                              []
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326
                                        v12 v11)
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v8))
                              _ -> coe v9
                       _ -> coe v9
                _ -> coe v9
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v10 v11 v12 v13 v14
           -> case coe v5 of
                (:) v15 v16
                  -> case coe v16 of
                       []
                         -> case coe v6 of
                              []
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326
                                        v15
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v10)
                                           (coe
                                              MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v12)
                                              (coe v14))))
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v8))
                              _ -> coe v9
                       _ -> coe v9
                _ -> coe v9
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v10
           -> case coe v10 of
                (:) v11 v12
                  -> case coe v12 of
                       []
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe
                                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v11
                                    v6)
                                 (coe v7))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                       _ -> coe v9
                _ -> coe v9
         _ -> coe v9)
-- Once.LinCore.VCode.Compile.InPlace.InCell.step
d_step_558 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_step_558 ~v0 v1 v2 v3 v4 v5 v6 = du_step_558 v1 v2 v3 v4 v5 v6
du_step_558 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_step_558 v0 v1 v2 v3 v4 v5
  = coe
      du_go_428 (coe v0) (coe v1) (coe v3) (coe du_root_394 (coe v5))
      (coe v4)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v5)
-- Once.LinCore.VCode.Compile.InPlace.InCell.outs
d_outs_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_outs_564 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_outs_564 v5
du_outs_564 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_outs_564 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> coe du_outs_564 (coe v3)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.InPlace.straight
d_straight_574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_straight_574 ~v0 v1 = du_straight_574 v1
du_straight_574 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_straight_574 v0
  = coe
      du_at_582 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
-- Once.LinCore.VCode.Compile.InPlace._.at
d_at_582 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_at_582 ~v0 v1 v2 = du_at_582 v1 v2
du_at_582 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_at_582 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))
      (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.InPlace.nullN
d_nullN_588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_nullN_588 ~v0 v1 v2 = du_nullN_588 v1 v2
du_nullN_588 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_nullN_588 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
                  -> coe
                       du_nullN_588
                       (coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v6 v0)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v0))
                          (coe v0))
                       (coe v4)
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v5 v6
                  -> case coe v6 of
                       0 -> coe
                              du_nullN_588
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v0))
                              (coe v4)
                       _ -> coe v2
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
           -> case coe v3 of
                (:) v4 v5
                  -> case coe v5 of
                       []
                         -> coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v4 v0
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.InPlace.null
d_null_612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_null_612 ~v0 = du_null_612
du_null_612 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_null_612
  = coe
      du_nullN_588 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.InPlace.Loops._.go
d_go_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [Integer] ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_go_632 ~v0 v1 v2 ~v3 v4 ~v5 ~v6 ~v7 = du_go_632 v1 v2 v4
du_go_632 ::
  Integer ->
  Integer ->
  Integer ->
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [Integer] ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_go_632 v0 v1 v2 = coe du_go_428 (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Compile.InPlace.Loops._.isRoot
d_isRoot_634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe Integer -> Integer -> Bool
d_isRoot_634 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 = du_isRoot_634
du_isRoot_634 :: Maybe Integer -> Integer -> Bool
du_isRoot_634 = coe du_isRoot_412
-- Once.LinCore.VCode.Compile.InPlace.Loops._.outs
d_outs_636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_outs_636 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 = du_outs_636
du_outs_636 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_outs_636 = coe du_outs_564
-- Once.LinCore.VCode.Compile.InPlace.Loops._.root
d_root_638 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_root_638 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 = du_root_638
du_root_638 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
du_root_638 = coe du_root_394
-- Once.LinCore.VCode.Compile.InPlace.Loops._.stays
d_stays_640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer -> Bool
d_stays_640 ~v0 ~v1 v2 ~v3 v4 ~v5 ~v6 ~v7 = du_stays_640 v2 v4
du_stays_640 :: Integer -> Integer -> Integer -> Integer -> Bool
du_stays_640 v0 v1 = coe du_stays_420 (coe v0) (coe v1)
-- Once.LinCore.VCode.Compile.InPlace.Loops._.step
d_step_642 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_step_642 ~v0 v1 v2 v3 v4 ~v5 ~v6 ~v7 = du_step_642 v1 v2 v3 v4
du_step_642 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_step_642 v0 v1 v2 v3
  = coe du_step_558 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.InPlace.Loops.r
d_r_644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_r_644 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 = du_r_644 v5
du_r_644 :: Integer -> Integer
du_r_644 v0 = coe v0
-- Once.LinCore.VCode.Compile.InPlace.Loops.m
d_m_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_m_646 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 = du_m_646 v5
du_m_646 :: Integer -> Integer
du_m_646 v0 = coe addInt (coe (1 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.InPlace.Loops.q
d_q_648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_q_648 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 = du_q_648 v5
du_q_648 :: Integer -> Integer
du_q_648 v0 = coe addInt (coe (2 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.InPlace.Loops.Blocks
d_Blocks_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()
d_Blocks_650 = erased
-- Once.LinCore.VCode.Compile.InPlace.Loops.nilK
d_nilK_652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_nilK_652 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 ~v7 v8 v9
  = du_nilK_652 v4 v5 v6 v8 v9
du_nilK_652 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_nilK_652 v0 v1 v2 v3 v4
  = coe
      du_by_662 (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renK_546
         (coe
            (\ v5 ->
               coe
                 MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                 (coe ltInt (coe v5) (coe v0)) (coe v5)
                 (coe
                    addInt
                    (coe
                       mulInt (coe addInt (coe (3 :: Integer)) (coe v1))
                       (coe addInt (coe (1 :: Integer)) (coe v3)))
                    (coe v5))))
         (coe v2))
-- Once.LinCore.VCode.Compile.InPlace.Loops._.by
d_by_662 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_by_662 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_by_662 v9 v10
du_by_662 ::
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_by_662 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_by_662 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> case coe v2 of
             (:) v3 v4
               -> case coe v4 of
                    [] -> coe v0 v3
                    _ -> coe v1
             _ -> coe v1
      _ -> coe v1
-- Once.LinCore.VCode.Compile.InPlace.Loops.loads
d_loads_674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_loads_674 ~v0 v1 v2 ~v3 v4 ~v5 ~v6 ~v7 v8
  = du_loads_674 v1 v2 v4 v8
du_loads_674 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_loads_674 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                 (coe addInt (coe v2) (coe v4)) (coe v0)
                 (coe addInt (coe (1 :: Integer)) (coe v4)))))
      (coe v3)
      (coe
         MAlonzo.Code.Data.List.Base.d_upTo_402
         (MAlonzo.Code.Data.Nat.Base.d_pred_196 (coe v1)))
-- Once.LinCore.VCode.Compile.InPlace.Loops.Laid.place
d_place_690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188] ->
  Integer -> Integer -> Integer
d_place_690 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12
            v13
  = du_place_690 v11 v12 v13
du_place_690 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188] ->
  Integer -> Integer -> Integer
du_place_690 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             0 -> coe v2
             _ -> let v5 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe
                    (coe
                       du_place_690 (coe v4) (coe v5)
                       (coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe du_outs_564 (coe v3))
                          (coe addInt (coe (2 :: Integer)) (coe v2))
                          (coe addInt (coe (1 :: Integer)) (coe v2))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.InPlace.Loops.Laid.lay
d_lay_710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_lay_710 ~v0 v1 v2 v3 v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11 v12 v13
  = du_lay_710 v1 v2 v3 v4 v9 v10 v11 v12 v13
du_lay_710 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_lay_710 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v7 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7)
      (:) v9 v10
        -> case coe v9 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 v11 v12
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe
                       du_step_558 (coe v0) (coe v1) (coe v2) (coe v3)
                       (coe v4 (addInt (coe (1 :: Integer)) (coe v8))) (coe v12))
                    (coe
                       (\ v13 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du_map_64
                            (\ v14 ->
                               coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v11)
                                    (coe
                                       du_moved_752 (coe v6) (coe du_outs_564 (coe v12)) (coe v13)))
                                 (coe
                                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                    (coe du_outs_564 (coe v12))
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                          (coe v5 (addInt (coe (1 :: Integer)) (coe v8))))
                                       (coe v14))
                                    (coe v14)))
                            (coe
                               du_lay_710 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                               (coe v6) (coe v10)
                               (coe
                                  MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                  (coe du_outs_564 (coe v12))
                                  (coe addInt (coe (2 :: Integer)) (coe v8))
                                  (coe addInt (coe (1 :: Integer)) (coe v8))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.InPlace.Loops.Laid._.relabel
d_relabel_730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_relabel_730 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12
              ~v13 ~v14 ~v15 v16
  = du_relabel_730 v11 v16
du_relabel_730 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_relabel_730 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_relabel_730 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v2)
             (coe v0 v3) (coe v4) (coe v0 v5) (coe v6)
      _ -> coe v1
-- Once.LinCore.VCode.Compile.InPlace.Loops.Laid._.moved
d_moved_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_moved_752 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12
            ~v13 ~v14 ~v15 v16 v17
  = du_moved_752 v11 v16 v17
du_moved_752 ::
  (Integer -> Integer) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_moved_752 v0 v1 v2
  = if coe v1 then coe v2 else coe du_relabel_730 (coe v0) (coe v2)
-- Once.LinCore.VCode.Compile.InPlace.Loops.Laid.all′
d_all'8242'_762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_all'8242'_762 ~v0 v1 v2 v3 v4 ~v5 ~v6 v7 v8 v9 v10
  = du_all'8242'_762 v1 v2 v3 v4 v7 v8 v9 v10
du_all'8242'_762 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_all'8242'_762 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_map_64
      (coe du_first_770 (coe v0) (coe v1) (coe v3))
      (coe
         du_lay_710 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6) (coe v7)
         (coe
            (\ v8 ->
               coe
                 du_place_690 (coe du_cs_768 (coe v4))
                 (coe addInt (coe (1 :: Integer)) (coe v8)) (coe v5)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v4)))
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v4)))
         (coe v5))
-- Once.LinCore.VCode.Compile.InPlace.Loops.Laid._.cs
d_cs_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_cs_768 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 = du_cs_768 v7
du_cs_768 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_cs_768 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v1 ->
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
-- Once.LinCore.VCode.Compile.InPlace.Loops.Laid._.first
d_first_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_first_770 ~v0 v1 v2 ~v3 v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
  = du_first_770 v1 v2 v4 v11
du_first_770 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_first_770 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v6)
                       (coe du_loads_674 (coe v0) (coe v1) (coe v2) (coe v7)))
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.InPlace.Loops.forward
d_forward_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_forward_780 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_forward_780 v1 v2 v3 v4 v5 v6 v7
du_forward_780 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_forward_780 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_map_64
      (\ v7 ->
         coe
           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
           (coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0)
              (coe (1 :: Integer))
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
              (coe (0 :: Integer))
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
           (coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v4) (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                       (coe (2 :: Integer))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    (coe
                       du_nilK_652 (coe v3) (coe v4) (coe v5) (coe (0 :: Integer))
                       (coe
                          (\ v8 ->
                             coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
                               (coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                 (coe v7))))
      (coe
         du_all'8242'_762 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)
         (coe (2 :: Integer)) (coe du_end_786 (coe v0) (coe v4) (coe v5))
         (coe du_exit_788 (coe v3) (coe v4) (coe v5)))
-- Once.LinCore.VCode.Compile.InPlace.Loops._.end
d_end_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_end_786 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 ~v7 v8 = du_end_786 v1 v5 v6 v8
du_end_786 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_end_786 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_null_612 v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
            (coe du_link_340))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0) (coe v3)
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
            (coe (2 :: Integer))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
            (coe du_m_646 (coe v1)) (coe v0))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
               (coe du_link_340))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0) (coe v3)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe (2 :: Integer))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.LinCore.VCode.Compile.InPlace.Loops._.exit
d_exit_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_exit_788 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 ~v7 v8
  = du_exit_788 v4 v5 v6 v8
du_exit_788 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_exit_788 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_null_612 v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         du_nilK_652 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe
            (\ v4 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                    (coe du_m_646 (coe v1)) (coe du_link_340) (coe v4))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
-- Once.LinCore.VCode.Compile.InPlace.Loops.back
d_back_800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_back_800 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_back_800 v1 v2 v3 v4 v5 v6 v7
du_back_800 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_back_800 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_map_64
      (\ v7 ->
         coe
           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
           (coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0)
              (coe (1 :: Integer))
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
              (coe (0 :: Integer))
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
           (coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82
                       (coe du_m_646 (coe v4)) (coe (0 :: Integer)))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                       (coe (2 :: Integer))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    (coe
                       du_nilK_652 (coe v3) (coe v4) (coe v5) (coe (0 :: Integer))
                       (coe
                          (\ v8 ->
                             coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
                               (coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                 (coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                             (coe du_q_648 (coe v4)) (coe v0) (coe du_link_340))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v0)
                                (coe du_link_340) (coe du_m_646 (coe v4)))
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                   (coe du_m_646 (coe v4)) (coe v0))
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v0)
                                      (coe du_q_648 (coe v4)))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0)
                                      (coe (3 :: Integer))
                                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                      (coe (2 :: Integer))
                                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             du_nilK_652 (coe v3) (coe v4) (coe v5) (coe (1 :: Integer))
                             (coe
                                (\ v8 ->
                                   coe
                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v2)
                                        (coe v8))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v0)
                                           (coe du_m_646 (coe v4)))
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                                           (coe (4 :: Integer))
                                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
                       (coe v7))))))
      (coe
         du_all'8242'_762 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)
         (coe (4 :: Integer)) (coe du_end_806 (coe v0) (coe v2) (coe v4))
         (\ v7 -> coe du_exit_808 (coe v2)))
-- Once.LinCore.VCode.Compile.InPlace.Loops._.end
d_end_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_end_806 ~v0 v1 ~v2 v3 ~v4 v5 ~v6 ~v7 v8 = du_end_806 v1 v3 v5 v8
du_end_806 ::
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_end_806 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
         (coe du_q_648 (coe v2)) (coe v0) (coe du_link_340))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v0)
            (coe du_link_340) (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v1) (coe v0))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v0)
                  (coe du_q_648 (coe v2)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0) (coe v3)
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                  (coe (4 :: Integer))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
-- Once.LinCore.VCode.Compile.InPlace.Loops._.exit
d_exit_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_exit_808 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 = du_exit_808 v3
du_exit_808 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_exit_808 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.InPlace.Loops.loop
d_loop_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_loop_820 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_loop_820 v1 v2 v3 v4 v5 v6 v7 v8
du_loop_820 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_loop_820 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v7
      then coe
             du_forward_780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6)
      else coe
             du_back_800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6)
