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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Dead where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.ChainFree
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.KnownBr
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Order
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.PeelCall
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.SameStore
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.TailCall
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Dead._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Dead._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Dead._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Dead._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Dead._.VBlock.body
d_body_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_body_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VBlock.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.blocks
d_blocks_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_blocks_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.entry
d_entry_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_entry_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.frame
d_frame_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_frame_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.name
d_name_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.retw
d_retw_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_retw_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0)
-- Once.LinCore.VCode.Compile.Dead.pure?
d_pure'63'_324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pure'63'_324 ~v0 v1 = du_pure'63'_324 v1
du_pure'63'_324 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pure'63'_324 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Dead.Walk.jlive
d_jlive_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
d_jlive_370 ~v0 v1 v2 v3 v4 = du_jlive_370 v1 v2 v3 v4
du_jlive_370 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
du_jlive_370 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
      (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_322
         (coe v0 v2) (coe v1 v2))
-- Once.LinCore.VCode.Compile.Dead.Walk.stepI
d_stepI_376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_376 ~v0 ~v1 ~v2 v3 v4 = du_stepI_376 v3 v4
du_stepI_376 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_376 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pure'63'_324 (coe v0))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe
                      MAlonzo.Code.Data.Bool.ListAction.du_any_14
                      (coe
                         (\ v4 ->
                            coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v4 v3))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332
                         (coe v0)))))
             (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v0)
                   (coe v2))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_330 (coe v0))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_322
                      (coe v3)
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332
                         (coe v0)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Dead.Walk.dc
d_dc_386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_dc_386 ~v0 v1 v2 v3 = du_dc_386 v1 v2 v3
du_dc_386 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_dc_386 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v3 v4
        -> coe
             du_stepI_376 (coe v3) (coe du_dc_386 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe du_jlive_370 (coe v0) (coe v1) (coe v3) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
                   (coe du_jlive_370 (coe v0) (coe v1) (coe v4) (coe v5))
                   (coe du_jlive_370 (coe v0) (coe v1) (coe v6) (coe v7))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Dead.deadAt
d_deadAt_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [[Integer]] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_deadAt_408 ~v0 v1 v2 = du_deadAt_408 v1 v2
du_deadAt_408 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [[Integer]] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_deadAt_408 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_234
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_dc_386
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_690
               (coe v1))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_704
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)))
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v2))
                 (coe
                    MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                    (coe
                       du_dc_386
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_690
                          (coe v1))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_704
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v2))))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0))
-- Once.LinCore.VCode.Compile.Dead.deadOnce
d_deadOnce_416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_deadOnce_416 v0 v1
  = coe
      du_deadAt_408 (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_908 (coe v0)
         (coe v1))
-- Once.LinCore.VCode.Compile.Dead.deadF
d_deadF_420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_deadF_420 v0 v1
  = coe
      d_deadOnce_416 (coe v0)
      (coe
         d_deadOnce_416 (coe v0) (coe d_deadOnce_416 (coe v0) (coe v1)))
-- Once.LinCore.VCode.Compile.Dead.deadA
d_deadA_424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_deadA_424 v0 v1
  = coe
      d_deadF_420 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.SameStore.du_sameF_482
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.ChainFree.du_chainF_1122
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_coalF_1858
               (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_reuseF_2236
                  (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_zfuseF_2288
                     (coe v1))))))
-- Once.LinCore.VCode.Compile.Dead.deadB
d_deadB_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_deadB_428 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Order.du_orderF_414
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.d_headsF_872
         (coe v0) (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.TailCall.d_tailF_534
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.KnownBr.du_knownF_490
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.PeelCall.d_peelF_920
                  (coe v0) (coe v2) (coe v3)))))
-- Once.LinCore.VCode.Compile.Dead.deadC
d_deadC_436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_deadC_436 v0 v1 v2
  = coe
      d_deadB_428 (coe v0) (coe v1)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe d_deadA_424 (coe v0) (coe v2))
