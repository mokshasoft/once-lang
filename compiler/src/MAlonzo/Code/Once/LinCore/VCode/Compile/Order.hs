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
import qualified MAlonzo.Code.Data.Bool.Base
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
d_body_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_body_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VBlock.params
d_params_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 -> [AgdaAny]
d_params_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.blocks
d_blocks_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
d_blocks_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.entry
d_entry_246 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_entry_246 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.frame
d_frame_248 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_frame_248 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_206 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.name
d_name_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_204 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.params
d_params_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> [AgdaAny]
d_params_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.retw
d_retw_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_retw_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_214 (coe v0)
-- Once.LinCore.VCode.Compile.Order.succsK
d_succsK_304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [Integer]
d_succsK_304 ~v0 v1 = du_succsK_304 v1
du_succsK_304 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [Integer]
du_succsK_304 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v1 v2
        -> coe du_succsK_304 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.succsAt
d_succsAt_326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer -> [Integer]
d_succsAt_326 ~v0 v1 v2 = du_succsAt_326 v1 v2
du_succsAt_326 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer -> [Integer]
du_succsAt_326 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         coe
           du_succsK_304
           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_628
         (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Order.firstFree
d_firstFree_334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Maybe Integer
d_firstFree_334 ~v0 v1 v2 = du_firstFree_334 v1 v2
du_firstFree_334 :: [Integer] -> [Integer] -> Maybe Integer
du_firstFree_334 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_294 v2 v0)
             (coe du_firstFree_334 (coe v0) (coe v3))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.walk
d_walk_344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  [Integer] -> Maybe Integer -> [Integer]
d_walk_344 ~v0 v1 v2 v3 v4 = du_walk_344 v1 v2 v3 v4
du_walk_344 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  [Integer] -> Maybe Integer -> [Integer]
du_walk_344 v0 v1 v2 v3
  = case coe v0 of
      0 -> coe MAlonzo.Code.Data.List.Base.du_reverse_444 v2
      _ -> let v4 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                  -> coe
                       du_walk_344 (coe v4) (coe v1)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v2))
                       (coe
                          MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                          (coe
                             du_firstFree_334
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v2))
                             (coe du_succsAt_326 (coe v1) (coe v5)))
                          (coe
                             du_firstFree_334
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v2))
                             (coe
                                MAlonzo.Code.Data.List.Base.d_upTo_402
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))))
                MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                  -> coe MAlonzo.Code.Data.List.Base.du_reverse_444 v2
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.Order.posOf
d_posOf_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Integer
d_posOf_366 ~v0 v1 v2 v3 = du_posOf_366 v1 v2 v3
du_posOf_366 :: [Integer] -> Integer -> Integer -> Integer
du_posOf_366 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v3) (coe v2)) (coe v1)
             (coe
                du_posOf_366 (coe v4) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.blocksIn
d_blocksIn_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
d_blocksIn_380 ~v0 v1 v2 v3 = du_blocksIn_380 v1 v2 v3
du_blocksIn_380 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
du_blocksIn_380 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v5 ->
                coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v5))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_relK_1844
                        (coe v0)
                        (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v5))))
                  (coe du_blocksIn_380 (coe v0) (coe v1) (coe v4)))
             (coe du_blocksIn_380 (coe v0) (coe v1) (coe v4))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_628
                (coe v1) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.orderWith
d_orderWith_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_orderWith_396 ~v0 v1 v2 = du_orderWith_396 v1 v2
du_orderWith_396 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_orderWith_396 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_216
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_204 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_206 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_relK_1844
         (coe du_posOf_366 (coe v1) (coe (0 :: Integer)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)))
      (coe
         du_blocksIn_380 (coe du_posOf_366 (coe v1) (coe (0 :: Integer)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0))
         (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_214 (coe v0))
-- Once.LinCore.VCode.Compile.Order.orderF
d_orderF_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_orderF_402 ~v0 v1 = du_orderF_402 v1
du_orderF_402 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_orderF_402 v0
  = coe
      du_orderWith_396 (coe v0)
      (coe
         du_walk_344
         (coe
            addInt (coe (1 :: Integer))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            du_firstFree_334 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe
                  du_succsK_304
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)))
               (coe
                  MAlonzo.Code.Data.List.Base.d_upTo_402
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)))))))
