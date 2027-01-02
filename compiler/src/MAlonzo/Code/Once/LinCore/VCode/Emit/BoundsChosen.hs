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

module MAlonzo.Code.Once.LinCore.VCode.Emit.BoundsChosen where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Bounds
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.High
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Emit.BoundsChosen._.VFun
d_VFun_14 a0 a1 = ()
-- Once.LinCore.VCode.Emit.BoundsChosen._.VFun.arms
d_arms_20 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_20 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen._.VFun.blocks
d_blocks_22 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_22 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen._.VFun.entry
d_entry_24 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_24 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen._.VFun.frame
d_frame_26 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_26 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen._.VFun.name
d_name_28 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_28 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen._.VFun.params
d_params_30 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_30 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen._.VFun.retw
d_retw_32 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_32 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen._.argBase
d_argBase_36 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
d_argBase_36 ~v0 = du_argBase_36
du_argBase_36 :: Integer
du_argBase_36
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_argBase_1128
-- Once.LinCore.VCode.Emit.BoundsChosen.to-≡
d_to'45''8801'_40 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_to'45''8801'_40 = erased
-- Once.LinCore.VCode.Emit.BoundsChosen.AllK._.boundE
d_boundE_50 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer
d_boundE_50 ~v0 v1 = du_boundE_50 v1
du_boundE_50 ::
  Integer -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer
du_boundE_50 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Bounds.d_boundE_152
      (coe (\ v1 -> v0)) (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen.AllK._.enter
d_enter_52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  Integer
d_enter_52 ~v0 v1 = du_enter_52 v1
du_enter_52 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  Integer
du_enter_52 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Bounds.d_enter_238
      (coe (\ v1 -> v0)) (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen.AllK._.heldT
d_heldT_54 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_heldT_54 ~v0 v1 = du_heldT_54 v1
du_heldT_54 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_heldT_54 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Bounds.d_heldT_248
      (coe (\ v1 -> v0)) (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen.AllK._.instrᵇ
d_instr'7495'_56 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_instr'7495'_56 ~v0 v1 = du_instr'7495'_56 v1
du_instr'7495'_56 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_instr'7495'_56 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Bounds.d_instr'7495'_164
      (coe (\ v1 -> v0)) (coe v0)
-- Once.LinCore.VCode.Emit.BoundsChosen.AllK.bound-k
d_bound'45'k_60 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bound'45'k_60 = erased
-- Once.LinCore.VCode.Emit.BoundsChosen.AllK.enter-k
d_enter'45'k_64 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_enter'45'k_64 = erased
-- Once.LinCore.VCode.Emit.BoundsChosen.AllK.held-k
d_held'45'k_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_held'45'k_74 = erased
-- Once.LinCore.VCode.Emit.BoundsChosen.AllK._.at
d_at_96 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_96 = erased
-- Once.LinCore.VCode.Emit.BoundsChosen.AllK.fits-k
d_fits'45'k_106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fits'45'k_106 = erased
-- Once.LinCore.VCode.Emit.BoundsChosen.AllK._.at
d_at_118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_118 = erased
-- Once.LinCore.VCode.Emit.BoundsChosen.C._.heldP
d_heldP_138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_heldP_138 ~v0 ~v1 v2 v3 ~v4 = du_heldP_138 v2 v3
du_heldP_138 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_heldP_138 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.High.du_heldP_592 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Emit.BoundsChosen.C._.progH
d_progH_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_progH_142 v0 v1 v2 v3 ~v4 = du_progH_142 v0 v1 v2 v3
du_progH_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
du_progH_142 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.High.d_progH_644 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Emit.BoundsChosen.C._.Emitted.emitAt
d_emitAt_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_emitAt_148 v0 v1 v2 v3 ~v4 = du_emitAt_148 v0 v1 v2 v3
du_emitAt_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
du_emitAt_148 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.High.d_emitAt_634 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Emit.BoundsChosen.C._.Emitted.pick
d_pick_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_pick_152 v0 v1 v2 v3 ~v4 = du_pick_152 v0 v1 v2 v3
du_pick_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
du_pick_152 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.High.d_pick_628 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Emit.BoundsChosen.C.progR
d_progR_156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_progR_156 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progR_3208 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v5) (coe v4)
-- Once.LinCore.VCode.Emit.BoundsChosen.C.held-all
d_held'45'all_168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_held'45'all_168 = erased
-- Once.LinCore.VCode.Emit.BoundsChosen.C.Chosen
d_Chosen_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> ()
d_Chosen_176 = erased
-- Once.LinCore.VCode.Emit.BoundsChosen.C.chosen
d_chosen_190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chosen_190 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_go_218 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.High.du_look_418 (coe v2)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.High.d_found_586 (coe v0)
            (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)))
-- Once.LinCore.VCode.Emit.BoundsChosen.C._.at
d_at_204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_204 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9
  = du_at_204 v2 v7 v8 v9
du_at_204 ::
  Integer ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_204 v0 v1 v2 v3
  = if coe v2
      then coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v3))
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (\ v4 -> v0))
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
-- Once.LinCore.VCode.Emit.BoundsChosen.C._.go
d_go_218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_218 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_at_204 (coe v2) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.High.du_heldP_592 (coe v2)
         (coe v3) (coe v7) (coe v5) (coe v6)
         (coe d_progR_156 v0 v1 v2 v3 v4 v7 v5 v6))
      erased
