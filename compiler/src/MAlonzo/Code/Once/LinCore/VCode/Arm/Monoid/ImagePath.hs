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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion
import qualified MAlonzo.Code.Once.LinCore.Events.FreeMonoid
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Events.Spends
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Run
import qualified MAlonzo.Code.Once.LinCore.Image.Simulation
import qualified MAlonzo.Code.Once.LinCore.Image.SimulationLoop
import qualified MAlonzo.Code.Once.LinCore.Image.SimulationRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Defs
d_Defs_52 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Hold
d_Hold_64 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.LF∙
d_LF'8729'_80 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_80 ~v0 ~v1 ~v2 = du_LF'8729'_80
du_LF'8729'_80 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_80
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.LTy
d_LTy_84 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Sig
d_Sig_110 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Tm
d_Tm_114 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Sig.info
d_info_692 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_692 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Sig.sA
d_sA_694 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_694 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Sig.sB
d_sB_696 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_696 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.MV
d_MV_784 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.ios
d_ios_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Events.Semantics.T_Io_3408]
d_ios_808 ~v0 ~v1 ~v2 = du_ios_808
du_ios_808 ::
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Events.Semantics.T_Io_3408]
du_ios_808
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_ios_3430
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.compᴵ
d_comp'7477'_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_comp'7477'_820 v0 ~v1 v2 = du_comp'7477'_820 v0 v2
du_comp'7477'_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du_comp'7477'_820 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.d_comp'7477'_1848 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.OutI
d_OutI_824 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
           a16 a17
  = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.OutI.bal
d_bal_830 ::
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bal_830 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Simulation.d_bal_3238 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.OutI.lp
d_lp_832 ::
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lp_832 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.OutI.mt
d_mt_834 ::
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_mt_834 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Simulation.d_mt_3232 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.OutI.steps
d_steps_836 ::
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186 ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570
d_steps_836 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Simulation.d_steps_3234 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.OutI.ts
d_ts_838 ::
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_TEv_1072]
d_ts_838 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Simulation.d_ts_3230 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.OutI.woven
d_woven_840 ::
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186 ->
  MAlonzo.Code.Once.LinCore.Events.FreeMonoid.T_Weave_56
d_woven_840 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Simulation.d_woven_3236 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Ctx
d_Ctx_844 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Ctx.Es
d_Es_850 ::
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_Es_850 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.SimulationLoop.d_Es_456 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Ctx.S
d_S_852 ::
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_S_852 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.SimulationLoop.d_S_458 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Ctx.Tr
d_Tr_854 ::
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
d_Tr_854 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.SimulationLoop.d_Tr_460 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Ctx.U
d_U_856 ::
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
d_U_856 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.SimulationLoop.d_U_462 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Ctx.eq
d_eq_858 ::
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eq_858 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Ctx.es
d_es_860 ::
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978
d_es_860 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.SimulationLoop.d_es_464 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Ctx.k
d_k_862 ::
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_k_862 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.SimulationLoop.d_k_470 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Ctx.os
d_os_864 ::
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968
d_os_864 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.SimulationLoop.d_os_468 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Ctx.ρ
d_ρ_866 ::
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168
d_ρ_866 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.SimulationLoop.d_ρ_472 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.rounds
d_rounds_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 -> Integer
d_rounds_876 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = coe
      MAlonzo.Code.Once.LinCore.Events.Spends.du_rounds_652 (coe v0)
      (coe v1) (coe v2) v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.LIST
d_LIST_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_LIST_880 ~v0 ~v1 ~v2 = du_LIST_880
du_LIST_880 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_LIST_880
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.MonoidAlg
d_MonoidAlg_882 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.NAT
d_NAT_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_NAT_886 ~v0 ~v1 ~v2 = du_NAT_886
du_NAT_886 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_NAT_886
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.NatAlg
d_NatAlg_888 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.MonoidAlg.addS
d_addS_894 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_MonoidAlg_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addS_894 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.MonoidAlg.consS
d_consS_896 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_MonoidAlg_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consS_896 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.MonoidAlg.genS
d_genS_898 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_MonoidAlg_1016 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978
d_genS_898 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.d_genS_1050
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.MonoidAlg.nilS
d_nilS_900 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_MonoidAlg_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_900 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.NatAlg.addS
d_addS_904 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_NatAlg_1116 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addS_904 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.NatAlg.consS
d_consS_906 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_NatAlg_1116 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consS_906 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.NatAlg.nilS
d_nilS_908 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_NatAlg_1116 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_908 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.FOut
d_FOut_912 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
           a16 a17
  = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.elems
d_elems_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [AgdaAny]
d_elems_916 ~v0 ~v1 ~v2 = du_elems_916
du_elems_916 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [AgdaAny]
du_elems_916 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_elems_1044
      v1
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.nels
d_nels_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [Integer]
d_nels_922 v0 ~v1 ~v2 = du_nels_922 v0
du_nels_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [Integer]
du_nels_922 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_nels_1056
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.FOut.fr
d_fr_926 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228
d_fr_926 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_fr_1354
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.FOut.nio
d_nio_928 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_928 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.FOut.n′
d_n'8242'_930 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298 ->
  Integer
d_n'8242'_930 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_n'8242'_1348
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.FOut.pl
d_pl_932 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298 ->
  AgdaAny
d_pl_932 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_pl_1358
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.FOut.r0
d_r0_934 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_934 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.FOut.run
d_run_936 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074
d_run_936 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_run_1352
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.FOut.t
d_t_938 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_938 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_t_1350
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.FOut.w
d_w_940 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_w_940 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_w_1346
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath.FoldPath
d_FoldPath_974 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
               a15 a16 a17 a18
  = ()
data T_FoldPath_974
  = C_spath_1020 MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298
                 MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186
-- Once.LinCore.VCode.Arm.Monoid.ImagePath.FoldPath.fo
d_fo_1014 ::
  T_FoldPath_974 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298
d_fo_1014 v0
  = case coe v0 of
      C_spath_1020 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.ImagePath.FoldPath.path
d_path_1016 ::
  T_FoldPath_974 ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186
d_path_1016 v0
  = case coe v0 of
      C_spath_1020 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.ImagePath.FoldPath.nio
d_nio_1018 ::
  T_FoldPath_974 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_1018 = erased
-- Once.LinCore.VCode.Arm.Monoid.ImagePath.pathOf
d_pathOf_1054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298 ->
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  T_FoldPath_974
d_pathOf_1054 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
              ~v14 v15 v16 v17 v18 v19
  = du_pathOf_1054 v0 v1 v2 v3 v4 v5 v6 v7 v8 v15 v16 v17 v18 v19
du_pathOf_1054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298 ->
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  T_FoldPath_974
du_pathOf_1054 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = coe
      C_spath_1020 v12
      (MAlonzo.Code.Once.LinCore.Image.SimulationRun.d_simI_1326
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v6))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v5 v7
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782) v8)
         (coe v9) (coe v10)
         (coe
            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_w_1346
               (coe v12))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_n'8242'_1348
               (coe v12)))
         (coe v11)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_t_1350
            (coe v12))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_run_1352
            (coe v12))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_pl_1358
            (coe v12))
         (coe v13))
-- Once.LinCore.VCode.Arm.Monoid.ImagePath.foldPath
d_foldPath_1090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_MonoidAlg_1016 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  T_FoldPath_974
d_foldPath_1090 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 ~v13 v14
                v15 v16 v17
  = du_foldPath_1090
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17
du_foldPath_1090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  T_FoldPath_974
du_foldPath_1090 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                 v15 v16
  = coe
      du_pathOf_1054 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 (coe v6))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))
      (coe v7) (coe v8) (coe v13) (coe v14) (coe v15)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_foldRun_1390
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
         (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
         (coe v14) (coe v15))
      (coe v16)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath.foldNatPath
d_foldNatPath_1128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_NatAlg_1116 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  T_FoldPath_974
d_foldNatPath_1128 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 ~v12 v13
                   v14 v15 v16
  = du_foldNatPath_1128
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v13 v14 v15 v16
du_foldNatPath_1128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.SimulationLoop.T_Ctx_430 ->
  T_FoldPath_974
du_foldNatPath_1128 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15
  = coe
      du_pathOf_1054 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))
      (coe v6) (coe v7) (coe v12) (coe v13) (coe v14)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_foldNatRun_1452
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
         (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
         (coe v14))
      (coe v15)
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Stk
d_Stk_2927 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Monoid.ImagePath._.Cfg
d_Cfg_2929 a0 a1 a2 a3 = ()
