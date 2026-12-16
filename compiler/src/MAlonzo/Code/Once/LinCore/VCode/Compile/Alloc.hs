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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc where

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
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Alloc._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VBlock.body
d_body_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_body_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VBlock.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.blocks
d_blocks_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_blocks_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.entry
d_entry_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_entry_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.frame
d_frame_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_frame_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.name
d_name_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.retw
d_retw_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_retw_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.memN
d_memN_306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_306 ~v0 v1 = du_memN_306 v1
du_memN_306 :: Integer -> [Integer] -> Bool
du_memN_306 v0
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe eqInt (coe v0))
-- Once.LinCore.VCode.Compile.Alloc.unionN
d_unionN_312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_unionN_312 ~v0 v1 v2 = du_unionN_312 v1 v2
du_unionN_312 :: [Integer] -> [Integer] -> [Integer]
du_unionN_312 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 v3 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe du_memN_306 v2 v3) (coe v3)
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v3))))
      (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.minusN
d_minusN_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_minusN_322 ~v0 v1 v2 = du_minusN_322 v1 v2
du_minusN_322 :: [Integer] -> [Integer] -> [Integer]
du_minusN_322 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_306 v2 v1))
      v0
-- Once.LinCore.VCode.Compile.Alloc.useI
d_useI_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_useI_330 ~v0 v1 = du_useI_330 v1
du_useI_330 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_useI_330 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v1 v2 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v1 v2 v3
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.defI
d_defI_332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_defI_332 ~v0 v1 = du_defI_332 v1
du_defI_332 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_defI_332 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v1 v2 v3 -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v1 v2 v3
        -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v1 v2 v3 v4
        -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.copyOf
d_copyOf_526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_copyOf_526 ~v0 v1 = du_copyOf_526 v1
du_copyOf_526 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_copyOf_526 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.Edges
d_Edges_534 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_534 = erased
-- Once.LinCore.VCode.Compile.Alloc.pairs
d_pairs_536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairs_536 ~v0 v1 v2 = du_pairs_536 v1 v2
du_pairs_536 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairs_536 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.List.Base.du_concatMap_246
              (coe
                 (\ v3 ->
                    coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe eqInt (coe v2) (coe v3))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3))
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
              (coe v1)))
      (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.Quiet
d_Quiet_546 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Quiet_546 = erased
-- Once.LinCore.VCode.Compile.Alloc.loud
d_loud_548 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
d_loud_548 ~v0 ~v1 ~v2 = du_loud_548
du_loud_548 :: Bool
du_loud_548 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
-- Once.LinCore.VCode.Compile.Alloc.Walk.jlive
d_jlive_558 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
d_jlive_558 ~v0 ~v1 v2 v3 v4 v5 = du_jlive_558 v2 v3 v4 v5
du_jlive_558 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
du_jlive_558 v0 v1 v2 v3
  = coe
      du_unionN_312 (coe v3) (coe du_minusN_322 (coe v0 v2) (coe v1 v2))
-- Once.LinCore.VCode.Compile.Alloc.Walk.atCall
d_atCall_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
d_atCall_564 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_atCall_564 v4 v5
du_atCall_564 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
du_atCall_564 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v3 v4 v5
           -> coe du_minusN_322 (coe v1) (coe v5)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v3 v4 v5 v6
           -> coe du_minusN_322 (coe v1) (coe v6)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Alloc.Walk.atSig
d_atSig_588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
d_atSig_588 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_atSig_588 v4 v5 v6
du_atSig_588 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
du_atSig_588 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Bool.C_false_8
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v4 v5 v6
                  -> coe du_minusN_322 (coe v2) (coe v6)
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Alloc.Walk.walkI
d_walkI_604 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkI_604 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_walkI_604 v4 v5 v6
du_walkI_604 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkI_604 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> case coe v6 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              du_unionN_312 (coe du_useI_330 (coe v1))
                              (coe du_minusN_322 (coe v3) (coe du_defI_332 (coe v1))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_536 (coe du_defI_332 (coe v1))
                                    (coe du_minusN_322 (coe v3) (coe du_copyOf_526 (coe v1))))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                    (coe
                                       du_pairs_536 (coe du_defI_332 (coe v1))
                                       (coe du_defI_332 (coe v1)))
                                    (coe v5)))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe du_unionN_312 (coe du_atCall_564 (coe v1) (coe v3)) (coe v7))
                                 (coe
                                    du_unionN_312 (coe du_atSig_588 (coe v0) (coe v1) (coe v3))
                                    (coe v8))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.walkQ
d_walkQ_618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkQ_618 ~v0 v1 v2 v3 v4 v5 = du_walkQ_618 v1 v2 v3 v4 v5
du_walkQ_618 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkQ_618 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v5 v6
        -> coe
             du_walkI_604 (coe v3) (coe v5)
             (coe
                du_walkQ_618 (coe v0) (coe v1) (coe v2)
                (coe
                   v0 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)) v6)
                (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_jlive_558 (coe v1) (coe v2) (coe v5) (coe v6))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v5 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_unionN_312
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   du_unionN_312
                   (coe du_jlive_558 (coe v1) (coe v2) (coe v6) (coe v7))
                   (coe du_jlive_558 (coe v1) (coe v2) (coe v8) (coe v9))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.walk3
d_walk3_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk3_650 ~v0 v1 v2 v3 v4 = du_walk3_650 v1 v2 v3 v4
du_walk3_650 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk3_650 v0 v1 v2 v3
  = coe
      du_walkQ_618 (coe v0) (coe v1) (coe v2)
      (coe v0 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) v3)
      (coe v3)
-- Once.LinCore.VCode.Compile.Alloc.Walk.walk
d_walk_654 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk_654 ~v0 v1 v2 v3 v4 = du_walk_654 v1 v2 v3 v4
du_walk_654 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk_654 v0 v1 v2 v3
  = coe
      du_liveOf_662
      (coe du_walk3_650 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.VCode.Compile.Alloc.Walk._.liveOf
d_liveOf_662 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_liveOf_662 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liveOf_662 v5
du_liveOf_662 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_liveOf_662 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.cross
d_cross_668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
d_cross_668 ~v0 v1 v2 v3 v4 = du_cross_668 v1 v2 v3 v4
du_cross_668 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
du_cross_668 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_walk3_650 (coe v0) (coe v1) (coe v2) (coe v3))))
-- Once.LinCore.VCode.Compile.Alloc.Walk.xcross
d_xcross_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
d_xcross_672 ~v0 v1 v2 v3 v4 = du_xcross_672 v1 v2 v3 v4
du_xcross_672 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
du_xcross_672 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_walk3_650 (coe v0) (coe v1) (coe v2) (coe v3))))
-- Once.LinCore.VCode.Compile.Alloc.blockAt
d_blockAt_676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190
d_blockAt_676 ~v0 v1 v2 = du_blockAt_676 v1 v2
du_blockAt_676 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190
du_blockAt_676 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_676 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.lookupL
d_lookupL_690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> Integer -> [Integer]
d_lookupL_690 ~v0 v1 v2 = du_lookupL_690 v1 v2
du_lookupL_690 :: [[Integer]] -> Integer -> [Integer]
du_lookupL_690 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_lookupL_690 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.paramsOf
d_paramsOf_704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer -> [Integer]
d_paramsOf_704 ~v0 v1 v2 = du_paramsOf_704 v1 v2
du_paramsOf_704 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer -> [Integer]
du_paramsOf_704 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_blockAt_676 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.eqN
d_eqN_710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_eqN_710 ~v0 v1 v2 = du_eqN_710 v1 v2
du_eqN_710 :: [Integer] -> [Integer] -> Bool
du_eqN_710 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe eqInt (coe v2) (coe v4)) (coe du_eqN_710 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.eqL
d_eqL_720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> [[Integer]] -> Bool
d_eqL_720 ~v0 v1 v2 = du_eqL_720 v1 v2
du_eqL_720 :: [[Integer]] -> [[Integer]] -> Bool
du_eqL_720 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe du_eqN_710 (coe v2) (coe v4))
                    (coe du_eqL_720 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.liveIns
d_liveIns_730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer -> [[Integer]] -> [[Integer]]
d_liveIns_730 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_nextOr_746 (coe v0) (coe v1) (coe v4) (coe v3)
                (coe
                   MAlonzo.Code.Data.List.Base.du_map_22
                   (coe
                      (\ v5 ->
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                           (coe
                              du_walk_654 (\ v6 v7 -> coe du_loud_548)
                              (coe du_lookupL_690 (coe v3)) (coe du_paramsOf_704 (coe v1))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v5)))))
                   (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc._.nextOr
d_nextOr_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer ->
  [[Integer]] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
d_nextOr_746 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_nextOr_746 v0 v4 v5 v6 v7
du_nextOr_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
du_nextOr_746 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqL_720 (coe v3) (coe v4)) (coe v4)
      (coe d_liveIns_730 (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.VCode.Compile.Alloc.copyPair
d_copyPair_758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_copyPair_758 ~v0 v1 = du_copyPair_758 v1
du_copyPair_758 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_copyPair_758 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> case coe v3 of
                (:) v5 v6
                  -> case coe v4 of
                       (:) v7 v8
                         -> case coe v8 of
                              []
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                                        (coe v5))
                                     (coe v8)
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.zipP
d_zipP_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_zipP_774 ~v0 v1 v2 = du_zipP_774 v1 v2
du_zipP_774 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_zipP_774 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             [] -> coe v1
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v4))
                    (coe du_zipP_774 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.movesC
d_movesC_790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_movesC_790 ~v0 v1 v2 = du_movesC_790 v1 v2
du_movesC_790 ::
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_movesC_790 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_copyPair_758 (coe v2))
             (coe du_movesC_790 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v2 v3
        -> coe du_zipP_774 (coe v3) (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_zipP_774 (coe v4) (coe v0 v3))
             (coe du_zipP_774 (coe v6) (coe v0 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.namesC
d_namesC_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
d_namesC_822 ~v0 v1 = du_namesC_822 v1
du_namesC_822 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
du_namesC_822 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> coe
             du_unionN_312 (coe du_useI_330 (coe v1))
             (coe
                du_unionN_312 (coe du_defI_332 (coe v1))
                (coe du_namesC_822 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph
d_Graph_844 a0 = ()
data T_Graph_844
  = C_graph_866 [Integer] [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] [Integer] [Integer]
-- Once.LinCore.VCode.Compile.Alloc.Graph.names
d_names_856 :: T_Graph_844 -> [Integer]
d_names_856 v0
  = case coe v0 of
      C_graph_866 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.confl
d_confl_858 ::
  T_Graph_844 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_858 v0
  = case coe v0 of
      C_graph_866 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.moves
d_moves_860 ::
  T_Graph_844 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_860 v0
  = case coe v0 of
      C_graph_866 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.cross
d_cross_862 :: T_Graph_844 -> [Integer]
d_cross_862 v0
  = case coe v0 of
      C_graph_866 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.xcross
d_xcross_864 :: T_Graph_844 -> [Integer]
d_xcross_864 v0
  = case coe v0 of
      C_graph_866 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.blkG
d_blkG_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkG_868 ~v0 v1 v2 v3 v4 = du_blkG_868 v1 v2 v3 v4
du_blkG_868 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkG_868 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3))
      (:) v4 v5
        -> coe
             du_blkStep_890 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe
                du_walk_654 (\ v6 v7 -> coe du_loud_548) (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v4)))
             (coe
                du_blkG_868 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.blkStep
d_blkStep_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkStep_890 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11
  = du_blkStep_890 v6 v7 v8 v9 v10 v11
du_blkStep_890 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkStep_890 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_536
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v3))
                                 (coe v0 v2))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_536
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v3))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198
                                       (coe v3)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                    (coe v8))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_movesC_790 (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v3)))
                                 (coe v10))
                              (coe
                                 du_unionN_312
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v3))
                                 (coe
                                    du_unionN_312
                                    (coe
                                       du_namesC_822
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200
                                          (coe v3)))
                                    (coe v11))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.livesF
d_livesF_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> [[Integer]]
d_livesF_908 v0 v1
  = coe
      d_liveIns_730 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1))
      (coe
         addInt
         (coe
            addInt (coe (2 :: Integer))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1))))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe (\ v2 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc.graphOf
d_graphOf_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> T_Graph_844
d_graphOf_916 v0 v1 v2
  = coe
      du_graphL_960 (coe v1) (coe v2)
      (coe d_livesF_908 (coe v0) (coe v2))
-- Once.LinCore.VCode.Compile.Alloc._.graphW
d_graphW_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_844
d_graphW_926 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_graphW_926 v1 v3 v4 v5 v6 v7
du_graphW_926 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_844
du_graphW_926 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           C_graph_866
                           (coe
                              du_unionN_312
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v1))
                              (coe
                                 du_unionN_312
                                 (coe
                                    du_namesC_822
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v1)))
                                 (coe v11)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_536
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v1))
                                 (coe v6))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_536
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v1))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226
                                       (coe v1)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                    (coe v8))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_movesC_790 (coe v3)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v1)))
                              (coe v10))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_foldr_216
                              (coe
                                 (\ v12 ->
                                    coe
                                      du_unionN_312
                                      (coe
                                         du_cross_668 (\ v13 v14 -> coe du_loud_548) (coe v2)
                                         (coe v3)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200
                                            (coe v12)))))
                              (coe
                                 du_cross_668 (\ v12 v13 -> coe du_loud_548) (coe v2) (coe v3)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v1)))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_foldr_216
                              (coe
                                 (\ v12 ->
                                    coe
                                      du_unionN_312
                                      (coe
                                         du_xcross_672 (coe v0) (coe v2) (coe v3)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200
                                            (coe v12)))))
                              (coe
                                 du_xcross_672 (coe v0) (coe v2) (coe v3)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v1)))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.graphP
d_graphP_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_844
d_graphP_952 ~v0 v1 ~v2 v3 v4 v5 = du_graphP_952 v1 v3 v4 v5
du_graphP_952 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_844
du_graphP_952 v0 v1 v2 v3
  = coe
      du_graphW_926 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         du_walk_654 (\ v4 v5 -> coe du_loud_548) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v1)))
      (coe
         du_blkG_868 (coe v2) (coe v3) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc._.graphL
d_graphL_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [[Integer]] -> T_Graph_844
d_graphL_960 ~v0 v1 ~v2 v3 v4 = du_graphL_960 v1 v3 v4
du_graphL_960 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [[Integer]] -> T_Graph_844
du_graphL_960 v0 v1 v2
  = coe
      du_graphP_952 (coe v0) (coe v1) (coe du_lookupL_690 (coe v2))
      (coe
         du_paramsOf_704
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc.Col
d_Col_966 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Col_966 = erased
-- Once.LinCore.VCode.Compile.Alloc.colOf
d_colOf_968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
d_colOf_968 ~v0 v1 v2 = du_colOf_968 v1 v2
du_colOf_968 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
du_colOf_968 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v4) (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_colOf_968 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.ends
d_ends_980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_ends_980 ~v0 v1 v2 = du_ends_980 v1 v2
du_ends_980 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_ends_980 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                 (coe v1))
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
              (coe
                 MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                 (coe
                    eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                    (coe v1))
                 (coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.colours
d_colours_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
d_colours_988 ~v0 v1 v2 = du_colours_988 v1 v2
du_colours_988 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
du_colours_988 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v4 ->
                coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                  (coe du_colours_988 (coe v0) (coe v3)))
             (coe du_colours_988 (coe v0) (coe v3))
             (coe du_colOf_968 (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.leastFree
d_leastFree_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_leastFree_1000 ~v0 v1 = du_leastFree_1000 v1
du_leastFree_1000 :: [Integer] -> Integer
du_leastFree_1000 v0
  = coe
      du_go_1008 (coe v0) (coe (0 :: Integer))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
-- Once.LinCore.VCode.Compile.Alloc._.go
d_go_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Integer
d_go_1008 ~v0 v1 v2 v3 = du_go_1008 v1 v2 v3
du_go_1008 :: [Integer] -> Integer -> Integer -> Integer
du_go_1008 v0 v1 v2
  = case coe v2 of
      0 -> coe v1
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_memN_306 v1 v0)
                (coe
                   du_go_1008 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v3))
                (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.pickFree
d_pickFree_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer] -> Integer
d_pickFree_1016 ~v0 v1 v2 v3 = du_pickFree_1016 v1 v2 v3
du_pickFree_1016 :: Integer -> [Integer] -> [Integer] -> Integer
du_pickFree_1016 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt
         (coe
            du_leastFree_1000
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v2)))
         (coe v0))
      (coe
         du_leastFree_1000
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v2)))
      (coe du_leastFree_1000 (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.pick
d_pick_1024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer] -> [Integer] -> Integer
d_pick_1024 ~v0 v1 v2 v3 v4 = du_pick_1024 v1 v2 v3 v4
du_pick_1024 ::
  Integer -> [Integer] -> [Integer] -> [Integer] -> Integer
du_pick_1024 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe du_pickFree_1016 (coe v0) (coe v1) (coe v2)
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_memN_306 v4 v1)
             (coe du_pick_1024 (coe v0) (coe v1) (coe v2) (coe v5)) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.wantM
d_wantM_1042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_844 -> [Integer] -> Integer -> [Integer]
d_wantM_1042 ~v0 v1 v2 v3 v4 = du_wantM_1042 v1 v2 v3 v4
du_wantM_1042 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_844 -> [Integer] -> Integer -> [Integer]
du_wantM_1042 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_memN_306 v3 v2)
      (coe
         MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
         (\ v4 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            du_colours_988 (coe v0)
            (coe du_ends_980 (coe d_moves_860 (coe v1)) (coe v3)))
         (coe du_colOf_968 (coe v0) (coe v3)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Alloc.wanted
d_wanted_1054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_844 -> [Integer] -> Integer -> [Integer]
d_wanted_1054 ~v0 v1 v2 v3 v4 = du_wanted_1054 v1 v2 v3 v4
du_wanted_1054 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_844 -> [Integer] -> Integer -> [Integer]
du_wanted_1054 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe du_wantM_1042 (coe v0) (coe v1) (coe v2))
      (coe du_ends_980 (coe d_confl_858 (coe v1)) (coe v3))
-- Once.LinCore.VCode.Compile.Alloc.colourAll
d_colourAll_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  T_Graph_844 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_colourAll_1064 ~v0 v1 v2 v3 v4 v5 v6
  = du_colourAll_1064 v1 v2 v3 v4 v5 v6
du_colourAll_1064 ::
  Integer ->
  Integer ->
  T_Graph_844 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_colourAll_1064 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      [] -> coe v5
      (:) v6 v7
        -> coe
             du_colourAll_1064 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                   (coe
                      du_pick_1024 (coe v0)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_colours_988 (coe v5)
                            (coe du_ends_980 (coe d_confl_858 (coe v2)) (coe v6)))
                         (coe
                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                            (coe
                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                               (coe du_memN_306 v6 (d_cross_862 (coe v2)))
                               (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v0)
                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                            (coe
                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                               (coe du_memN_306 v6 (d_xcross_864 (coe v2)))
                               (coe
                                  MAlonzo.Code.Data.List.Base.d_upTo_402
                                  (MAlonzo.Code.Data.Nat.Base.d__'8851'__236 (coe v1) (coe v0)))
                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                      (coe du_wanted_1054 (coe v5) (coe v2) (coe v3) (coe v6))
                      (coe
                         du_colours_988 (coe v5)
                         (coe du_ends_980 (coe d_moves_860 (coe v2)) (coe v6)))))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.succsC
d_succsC_1094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
d_succsC_1094 ~v0 v1 = du_succsC_1094 v1
du_succsC_1094 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
du_succsC_1094 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> coe du_succsC_1094 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.succsOf
d_succsOf_1116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer -> [Integer]
d_succsOf_1116 ~v0 v1 v2 = du_succsOf_1116 v1 v2
du_succsOf_1116 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer -> [Integer]
du_succsOf_1116 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         coe
           du_succsC_1094
           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_blockAt_676 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.backE
d_backE_1124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backE_1124 ~v0 v1 v2 v3 v4 v5 = du_backE_1124 v1 v2 v3 v4 v5
du_backE_1124 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backE_1124 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v3) (coe v2))
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_any_14
            (coe
               (\ v5 ->
                  MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v5) (coe v2)))
            (coe v0 v3)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1 v3) (coe v4))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Alloc.cat2
d_cat2_1138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cat2_1138 ~v0 v1 v2 = du_cat2_1138 v1 v2
du_cat2_1138 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cat2_1138 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v4))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backC
d_backC_1148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backC_1148 ~v0 v1 v2 v3 v4 = du_backC_1148 v1 v2 v3 v4
du_backC_1148 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backC_1148 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v4 v5
        -> coe du_backC_1148 (coe v0) (coe v1) (coe v2) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v4 v5
        -> coe du_backE_1124 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v4 v5 v6 v7 v8
        -> coe
             du_cat2_1138
             (coe du_backE_1124 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6))
             (coe du_backE_1124 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backF
d_backF_1200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backF_1200 ~v0 v1 v2 v3 v4 = du_backF_1200 v1 v2 v3 v4
du_backF_1200 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backF_1200 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3)
      (:) v4 v5
        -> coe
             du_cat2_1138
             (coe
                du_backC_1148 (coe v0) (coe v1) (coe v2)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v4)))
             (coe
                du_backF_1200 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backFirst
d_backFirst_1218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
d_backFirst_1218 ~v0 v1 v2 = du_backFirst_1218 v1 v2
du_backFirst_1218 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
du_backFirst_1218 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                (\ v4 -> coe du_memN_306 v4 v2) v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_306 v4 v2))
                        (coe du_memN_306 v4 v3))
                   v1)
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_306 v4 v2))
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_306 v4 v3)))
                   v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.allocF
d_allocF_1232 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocF_1232 v0 v1 v2 v3 v4
  = coe
      du_allocG_1258 (coe v1) (coe v2)
      (coe
         du_backF_1200
         (coe
            du_succsOf_1116
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v4)))
         (coe
            du_paramsOf_704
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v4)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v4)))
      (coe d_graphOf_916 (coe v0) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Alloc._.allocC
d_allocC_1246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocC_1246 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_allocC_1246 v5
du_allocC_1246 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocC_1246 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         (\ v1 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (\ v2 -> v2)
              (0 :: Integer) (coe du_colOf_968 (coe v0) (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 ->
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                 (coe
                    addInt (coe (1 :: Integer))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))))
         (coe (0 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Compile.Alloc._.allocG
d_allocG_1258 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_844 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocG_1258 ~v0 v1 v2 ~v3 ~v4 v5 v6 = du_allocG_1258 v1 v2 v5 v6
du_allocG_1258 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_844 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocG_1258 v0 v1 v2 v3
  = coe
      du_allocC_1246
      (coe
         du_colourAll_1064 (coe v0) (coe v1) (coe v3)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
         (coe du_backFirst_1218 (coe v2) (coe d_names_856 (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
