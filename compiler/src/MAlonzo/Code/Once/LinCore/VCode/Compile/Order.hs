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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Order where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Order._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Order._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Order._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Order._.VBlock.body
d_body_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_body_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VBlock.params
d_params_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 -> [AgdaAny]
d_params_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.blocks
d_blocks_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
d_blocks_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.entry
d_entry_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_entry_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.frame
d_frame_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_frame_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.name
d_name_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.params
d_params_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> [AgdaAny]
d_params_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.retw
d_retw_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_retw_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v0)
-- Once.LinCore.VCode.Compile.Order.succsK
d_succsK_324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
d_succsK_324 ~v0 v1 = du_succsK_324 v1
du_succsK_324 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
du_succsK_324 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> coe du_succsK_324 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.succsAt
d_succsAt_346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> [Integer]
d_succsAt_346 ~v0 v1 v2 = du_succsAt_346 v1 v2
du_succsAt_346 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> [Integer]
du_succsAt_346 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         coe
           du_succsK_324
           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_674
         (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Order.firstFree
d_firstFree_354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Maybe Integer
d_firstFree_354 ~v0 v1 v2 = du_firstFree_354 v1 v2
du_firstFree_354 :: [Integer] -> [Integer] -> Maybe Integer
du_firstFree_354 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v2 v0)
             (coe du_firstFree_354 (coe v0) (coe v3))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.goOn
d_goOn_364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> [Integer] -> [Integer]
d_goOn_364 ~v0 v1 v2 = du_goOn_364 v1 v2
du_goOn_364 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> [Integer] -> [Integer]
du_goOn_364 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.Bool.ListAction.du_any_14
              (coe
                 (\ v3 ->
                    MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v3
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1)))))
              (coe du_succsAt_346 (coe v0) (coe v2))))
-- Once.LinCore.VCode.Compile.Order.nextOf
d_nextOf_374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> [Integer] -> Maybe Integer
d_nextOf_374 ~v0 v1 v2 v3 = du_nextOf_374 v1 v2 v3
du_nextOf_374 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> [Integer] -> Maybe Integer
du_nextOf_374 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe du_firstFree_354 (coe v1) (coe du_goOn_364 v0 v1 v2))
      (coe du_firstFree_354 (coe v1) (coe v2))
-- Once.LinCore.VCode.Compile.Order.cut
d_cut_382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cut_382 ~v0 v1 v2 v3 = du_cut_382 v1 v2 v3
du_cut_382 ::
  Integer ->
  [Integer] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cut_382 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v3) (coe v0))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe
                      MAlonzo.Code.Data.List.Base.du_reverse_444
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v1)))
                   (coe v4)))
             (coe
                du_cut_382 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.turn
d_turn_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> [Integer] -> Maybe [Integer]
d_turn_396 ~v0 v1 v2 v3 = du_turn_396 v1 v2 v3
du_turn_396 :: Integer -> Integer -> [Integer] -> Maybe [Integer]
du_turn_396 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         du_cut_382 (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v2))
      (coe
         (\ v3 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 du_cut_382 (coe v0)
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)))
              (coe
                 (\ v4 ->
                    coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
                         (coe
                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))))))
-- Once.LinCore.VCode.Compile.Order.turned
d_turned_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_turned_408 ~v0 v1 v2 = du_turned_408 v1 v2
du_turned_408 :: [Integer] -> [Integer] -> [Integer]
du_turned_408 v0 v1
  = case coe v0 of
      (:) v2 v3
        -> case coe v3 of
             (:) v4 v5
               -> case coe v5 of
                    []
                      -> coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v2 v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v4 v1))
                           (coe
                              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (\ v6 -> v6) v1
                              (coe
                                 MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                                 (coe du_turn_396 (coe v2) (coe v4) (coe v1))
                                 (coe du_turn_396 (coe v4) (coe v2) (coe v1))))
                           (coe v1)
                    _ -> coe v1
             _ -> coe v1
      _ -> coe v1
-- Once.LinCore.VCode.Compile.Order.walk
d_walk_422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> Maybe Integer -> [Integer]
d_walk_422 ~v0 v1 v2 v3 v4 = du_walk_422 v1 v2 v3 v4
du_walk_422 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> Maybe Integer -> [Integer]
du_walk_422 v0 v1 v2 v3
  = case coe v0 of
      0 -> coe MAlonzo.Code.Data.List.Base.du_reverse_444 v2
      _ -> let v4 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                  -> coe
                       du_walk_422 (coe v4) (coe v1)
                       (coe
                          du_turned_408 (coe du_succsAt_346 (coe v1) (coe v5))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v2)))
                       (coe
                          MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                          (coe
                             du_nextOf_374 (coe v1)
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v2))
                             (coe du_succsAt_346 (coe v1) (coe v5)))
                          (coe
                             du_firstFree_354
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v2))
                             (coe
                                MAlonzo.Code.Data.List.Base.d_upTo_402
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))))
                MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                  -> coe MAlonzo.Code.Data.List.Base.du_reverse_444 v2
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.Order.posOf
d_posOf_444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Integer
d_posOf_444 ~v0 v1 v2 v3 = du_posOf_444 v1 v2 v3
du_posOf_444 :: [Integer] -> Integer -> Integer -> Integer
du_posOf_444 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v3) (coe v2)) (coe v1)
             (coe
                du_posOf_444 (coe v4) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.blocksIn
d_blocksIn_458 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
d_blocksIn_458 ~v0 v1 v2 v3 = du_blocksIn_458 v1 v2 v3
du_blocksIn_458 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
du_blocksIn_458 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v5 ->
                coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v5))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_relK_1890
                        (coe v0)
                        (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v5))))
                  (coe du_blocksIn_458 (coe v0) (coe v1) (coe v4)))
             (coe du_blocksIn_458 (coe v0) (coe v1) (coe v4))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_674
                (coe v1) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.orderWith
d_orderWith_474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_orderWith_474 ~v0 v1 v2 = du_orderWith_474 v1 v2
du_orderWith_474 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_orderWith_474 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_242
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_relK_1890
         (coe du_posOf_444 (coe v1) (coe (0 :: Integer)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0)))
      (coe
         du_blocksIn_458 (coe du_posOf_444 (coe v1) (coe (0 :: Integer)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0))
         (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v0))
-- Once.LinCore.VCode.Compile.Order.orderF
d_orderF_480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_orderF_480 ~v0 v1 = du_orderF_480 v1
du_orderF_480 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_orderF_480 v0
  = coe
      du_orderWith_474 (coe v0)
      (coe
         du_walk_422
         (coe
            addInt (coe (1 :: Integer))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            du_firstFree_354 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe
                  du_succsK_324
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0)))
               (coe
                  MAlonzo.Code.Data.List.Base.d_upTo_402
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)))))))
